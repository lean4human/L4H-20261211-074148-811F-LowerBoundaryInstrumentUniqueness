import Mathlib
import D5.S3.Quantum.Measurement.DeferredInstrumentUniqueness


namespace LowerInstrument

variable {d : ℕ} [NeZero d]

/-- Reflection about the input label. -/
def reflect (j x : Fin d) : Fin d := j + j - x

lemma reflect_involution (j : Fin d) : Function.Involutive (reflect j) := by
  intro x
  unfold reflect
  abel

@[simp] lemma reflect_self (j : Fin d) : reflect j j = j := by
  unfold reflect
  abel

lemma reflect_eq_center_iff (j x : Fin d) : reflect j x = j ↔ x = j := by
  constructor
  · intro h
    have := (reflect_involution j x).symm.trans (congrArg (reflect j) h)
    simpa using this
  · intro h
    rw [h, reflect_self]

lemma reflect_shift (j x k : Fin d) : reflect (k+j) (k+x) = k + reflect j x := by
  unfold reflect
  abel

lemma reflect_nontrivial (hd : 3 ≤ d) : ∃ j x : Fin d, j ≠ x ∧ reflect j x ≠ x := by
  let j : Fin d := ⟨1, by omega⟩
  let x : Fin d := 0
  refine ⟨j, x, ?_, ?_⟩
  · intro e
    have hv := congrArg Fin.val e
    simp [j, x] at hv
  · intro e
    have hv := congrArg Fin.val e
    simp [reflect, j, x, Fin.val_add, Nat.mod_eq_of_lt (show 2 < d by omega)] at hv

lemma sum_reflect_excluding_center {A : Type} [AddCommMonoid A]
    (j : Fin d) (f : Fin d → A) :
    (∑ x : Fin d, if x = j then 0 else f (reflect j x)) =
      ∑ x : Fin d, if x = j then 0 else f x := by
  classical
  let e : Fin d ≃ Fin d := ⟨reflect j, reflect j, reflect_involution j, reflect_involution j⟩
  apply Fintype.sum_equiv e
  intro x
  change (if x = j then 0 else f (reflect j x)) =
    (if reflect j x = j then 0 else f (reflect j x))
  simp only [reflect_eq_center_iff]

end LowerInstrument



namespace LowerInstrument

lemma scalar_identities {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (htl : -1 / ((d : ℝ)^2-1) ≤ t) (htu : t ≤ 1) :
    let b := Real.sqrt (1-t)
    let c := Real.sqrt (1 + ((d : ℝ)^2-1)*t)
    let a := (c-b)/(d : ℝ)
    let h := a+2*b/(d : ℝ)
    let s := -2*(1-t+Real.sqrt ((1-(d : ℝ)^2)*t^2+((d : ℝ)^2-2)*t+1))/(d : ℝ)^2
    b^2 = 1-t ∧ h^2-2*h*b/(d : ℝ) = t ∧ s = -2*h*b/(d : ℝ) ∧
      b^2+h^2 = 1-s := by
  dsimp only
  let b : ℝ := Real.sqrt (1-t)
  let c : ℝ := Real.sqrt (1 + ((d : ℝ)^2-1)*t)
  let h : ℝ := (c-b)/(d : ℝ)+2*b/(d : ℝ)
  have dd : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have d0 : (d : ℝ) ≠ 0 := by positivity
  have dpos : 0 < (d : ℝ)^2-1 := by nlinarith
  have hC : 0 ≤ 1 + ((d : ℝ)^2-1)*t := by
    have hh := (div_le_iff₀ dpos).1 htl
    nlinarith
  have hb : b^2 = 1-t := Real.sq_sqrt (by linarith)
  have hc : c^2 = 1+((d : ℝ)^2-1)*t := Real.sq_sqrt hC
  have hEq : h = (c+b)/(d : ℝ) := by dsimp [h]; ring
  have ht : h^2-2*h*b/(d : ℝ) = t := by
    rw [hEq]; field_simp; nlinarith [hb, hc]
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hdisc : (1-(d : ℝ)^2)*t^2+((d : ℝ)^2-2)*t+1 = (b*c)^2 := by
    rw [mul_pow, hb, hc]; ring
  have hsqrt : Real.sqrt ((1-(d : ℝ)^2)*t^2+((d : ℝ)^2-2)*t+1) = b*c := by
    rw [hdisc, Real.sqrt_sq (mul_nonneg hb0 hc0)]
  let s : ℝ := -2*(1-t+Real.sqrt ((1-(d : ℝ)^2)*t^2+((d : ℝ)^2-2)*t+1))/(d : ℝ)^2
  have hs : s = -2*h*b/(d : ℝ) := by
    dsimp [s]
    rw [hsqrt, ← hb, hEq]
    field_simp
    ring
  change b^2 = 1-t ∧ h^2-2*h*b/(d : ℝ) = t ∧ s = -2*h*b/(d : ℝ) ∧
      b^2+h^2 = 1-s
  refine ⟨hb, ht, hs, ?_⟩
  have hh : h^2 = t + 2*h*b/(d : ℝ) := sub_eq_iff_eq_add.mp ht
  rw [hb, hh, hs]
  ring

end LowerInstrument



open scoped BigOperators ComplexOrder MatrixOrder

namespace LowerInstrument

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def proj {d : ℕ} (x : Fin d) : Mat d := Matrix.single x x 1

def amp {d : ℕ} (h b : ℝ) (x : Fin d) (i : Fin d) : ℂ :=
  (h : ℂ) - if i = x then (b : ℂ) else 0

def diagonalPart {d : ℕ} (h b : ℝ) (x : Fin d) (ρ : Mat d) : Mat d :=
  Matrix.diagonal (amp h b x) * ρ * Matrix.diagonal (amp h b x)

lemma diagonalPart_apply {d : ℕ} (h b : ℝ) (x : Fin d) (ρ : Mat d) (i j : Fin d) :
    diagonalPart h b x ρ i j = amp h b x i * ρ i j * amp h b x j := by
  simp [diagonalPart, Matrix.diagonal_mul, Matrix.mul_diagonal]

def sendPart {d : ℕ} (r : Fin d → Fin d → Fin d) (x : Fin d) (ρ : Mat d) : Mat d :=
  ∑ j : Fin d, if x = j then 0 else ρ j j • proj (r j x)

noncomputable def basisInstrument {d : ℕ} (r : Fin d → Fin d → Fin d)
    (h b : ℝ) (x : Fin d) : Mat d →ₗ[ℂ] Mat d where
  toFun ρ := (1 / (d : ℂ)) • ((b^2 : ℂ) • sendPart r x ρ + diagonalPart h b x ρ)
  map_add' ρ σ := by
    have hs : sendPart r x (ρ+σ) = sendPart r x ρ + sendPart r x σ := by
      unfold sendPart
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp [add_smul]
    rw [hs]
    ext i j
    simp only [smul_add, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      diagonalPart_apply]
    ring
  map_smul' c ρ := by
    have hs : sendPart r x (c • ρ) = c • sendPart r x ρ := by
      unfold sendPart
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs <;> simp [smul_smul]
    rw [hs]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      diagonalPart_apply, RingHom.id_apply]
    ring

lemma basisInstrument_apply {d : ℕ} (r : Fin d → Fin d → Fin d)
    (h b : ℝ) (x : Fin d) (ρ : Mat d) : basisInstrument r h b x ρ =
    (1 / (d : ℂ)) • ((b^2 : ℂ) • sendPart r x ρ + diagonalPart h b x ρ) := rfl

end LowerInstrument



open scoped BigOperators ComplexOrder MatrixOrder

namespace LowerInstrument

variable {d : ℕ}

lemma proj_trace (x : Fin d) : Matrix.trace (proj x) = 1 := by
  simp [proj, Matrix.trace_single_eq_same]

lemma proj_sum : ∑ x : Fin d, proj x = (1 : Mat d) := by
  unfold proj
  exact Matrix.sum_single_one

lemma sendPart_trace (r : Fin d → Fin d → Fin d) (x : Fin d) (ρ : Mat d) :
    Matrix.trace (sendPart r x ρ) = Matrix.trace ρ - ρ x x := by
  unfold sendPart
  rw [Matrix.trace_sum]
  have hp : ∀ j : Fin d,
      Matrix.trace (if x = j then (0 : Mat d) else ρ j j • proj (r j x)) =
        ρ j j - if j=x then ρ j j else 0 := by
    intro j
    by_cases heq : x=j
    · subst j; simp
    · have hne : j ≠ x := Ne.symm heq
      simp [heq, hne, Matrix.trace_smul, proj_trace]
  simp_rw [hp, Finset.sum_sub_distrib]
  simp [Matrix.trace, Matrix.diag]

lemma diagonal_trace (h b : ℝ) (x : Fin d) (ρ : Mat d) :
    Matrix.trace (diagonalPart h b x ρ) =
      (h^2 : ℂ) * Matrix.trace ρ + ((b^2 : ℂ)-2*(h : ℂ)*b)*ρ x x := by
  simp only [Matrix.trace, Matrix.diag_apply, diagonalPart_apply]
  have hp : ∀ i : Fin d, amp h b x i * ρ i i * amp h b x i =
      (h^2 : ℂ)*ρ i i + if i=x then ((b^2 : ℂ)-2*(h : ℂ)*b)*ρ x x else 0 := by
    intro i
    by_cases heq : i=x
    · subst i; simp [amp]; ring
    · simp [amp, heq]; ring
  simp_rw [hp, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp

lemma trace_basis (r : Fin d → Fin d → Fin d) (h b : ℝ) (x : Fin d) (ρ : Mat d) :
    Matrix.trace (basisInstrument r h b x ρ) =
      (1/(d : ℂ))*(((b^2 : ℂ)+h^2)*Matrix.trace ρ - 2*(h : ℂ)*b*ρ x x) := by
  rw [basisInstrument_apply, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
    sendPart_trace, diagonal_trace]
  simp only [smul_eq_mul]
  ring

end LowerInstrument



open scoped BigOperators ComplexOrder MatrixOrder

namespace LowerInstrument

variable {d : ℕ}

lemma proj_exclude (j : Fin d) : (∑ x : Fin d, if x=j then 0 else proj x) = 1-proj j := by
  have h : ∀ x : Fin d, (if x=j then 0 else proj x) = proj x - if x=j then proj x else 0 := by
    intro x; by_cases hx : x=j <;> simp [hx]
  simp_rw [h, Finset.sum_sub_distrib, proj_sum]
  simp

lemma sendPart_sum (r : Fin d → Fin d → Fin d)
    (hr : ∀ j, (∑ x : Fin d, if x=j then 0 else proj (r j x)) = 1-proj j)
    (ρ : Mat d) : (∑ x : Fin d, sendPart r x ρ) =
      (Matrix.trace ρ) • (1 : Mat d) - Matrix.diagonal (fun i => ρ i i) := by
  unfold sendPart
  rw [Finset.sum_comm]
  have h (j : Fin d) : (∑ x : Fin d, if x=j then 0 else ρ j j • proj (r j x)) =
      ρ j j • (1-proj j) := by
    rw [← hr j, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x=j <;> simp [hx]
  simp_rw [h, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  have hp : (∑ j : Fin d, ρ j j • proj j) = Matrix.diagonal (fun i => ρ i i) := by
    ext i k
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, proj, Matrix.single]
    by_cases e : i=k
    · subst k; simp
    · have hh : ∀ x : Fin d, ¬ (x=i ∧ x=k) := by
        intro x hx; exact e (hx.1.symm.trans hx.2)
      simp [hh, e]
  rw [hp]
  rfl

lemma diagonalPart_sum_apply (h b : ℝ) (ρ : Mat d) (i j : Fin d) :
    (∑ x : Fin d, diagonalPart h b x ρ) i j =
      ((d : ℂ)*(h^2 : ℂ)-2*(h : ℂ)*b)*ρ i j +
        if i=j then (b^2 : ℂ)*ρ i j else 0 := by
  simp only [Matrix.sum_apply, diagonalPart_apply]
  have he (x : Fin d) : amp h b x i * ρ i j * amp h b x j =
      (h^2 : ℂ)*ρ i j - (if x=i then (h : ℂ)*b*ρ i j else 0) -
        (if x=j then (h : ℂ)*b*ρ i j else 0) +
        (if x=i ∧ x=j then (b^2 : ℂ)*ρ i j else 0) := by
    have rev (z : Fin d) : (if z=x then (b : ℂ) else 0) = (if x=z then (b : ℂ) else 0) := by
      by_cases e : z=x
      · subst z; simp
      · simp [e, Ne.symm e]
    simp only [amp, rev]
    by_cases hi : x=i
    · by_cases hj : x=j
      · simp only [ite_eq_left hi, ite_eq_left hj, ite_eq_left (And.intro hi hj)]
        ring
      · simp only [ite_eq_left hi, ite_eq_right hj, ite_eq_right (fun e : x=i ∧ x=j => hj e.2)]
        ring
    · by_cases hj : x=j
      · simp only [ite_eq_right hi, ite_eq_left hj, ite_eq_right (fun e : x=i ∧ x=j => hi e.1)]
        ring
      · simp only [ite_eq_right hi, ite_eq_right hj, ite_eq_right (fun e : x=i ∧ x=j => hi e.1)]
        ring
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  by_cases ei : i=j
  · subst j; simp; ring
  · have hh : ∀ x : Fin d, ¬ (x=i ∧ x=j) := by
      intro x hx; exact ei (hx.1.symm.trans hx.2)
    simp [hh, ei]
    ring

end LowerInstrument



open scoped BigOperators ComplexOrder MatrixOrder

namespace LowerInstrument

variable {d : ℕ}

lemma basis_channel (hd : 0 < d) (r : Fin d → Fin d → Fin d)
    (hr : ∀ j, (∑ x : Fin d, if x=j then 0 else proj (r j x)) = 1-proj j)
    (h b : ℝ) (ρ : Mat d) :
    (∑ x : Fin d, basisInstrument r h b x ρ) =
      ((h^2 : ℂ)-2*(h : ℂ)*b/(d : ℂ)) • ρ +
      ((b^2 : ℂ)/(d : ℂ)*Matrix.trace ρ) • (1 : Mat d) := by
  simp_rw [basisInstrument_apply]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.smul_sum,
    sendPart_sum r hr ρ]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
    diagonalPart_sum_apply, Matrix.one_apply, Matrix.diagonal_apply]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  by_cases he : i=j
  · subst j
    simp
    field_simp
    ring
  · simp [he]
    field_simp

lemma standard_reflected_sum [NeZero d] (j : Fin d) :
    (∑ x : Fin d, if x=j then 0 else proj (reflect j x)) = 1-proj j := by
  rw [sum_reflect_excluding_center, proj_exclude]

lemma send_on_proj (r : Fin d → Fin d → Fin d) (x j : Fin d) (hx : x≠j) :
    sendPart r x (proj j) = proj (r j x) := by
  unfold sendPart
  have he (i : Fin d) : (if x=i then 0 else (proj j i i) • proj (r i x)) =
      if i=j then proj (r j x) else 0 := by
    by_cases hi : i=j
    · subst i; simp [proj, Matrix.single, hx]
    · by_cases hxi : x=i <;> simp [proj, Matrix.single, hi, Ne.symm hi, hxi]
  simp_rw [he]
  simp

lemma different_reflection (hd : 3 ≤ d) [NeZero d] {h b : ℝ} (hb : b ≠ 0) :
    ∃ x : Fin d, ∃ ρ : Mat d,
      basisInstrument reflect h b x ρ ≠ basisInstrument (fun _ x => x) h b x ρ := by
  obtain ⟨j, x, hjx, hrx⟩ := reflect_nontrivial hd
  refine ⟨x, proj j, ?_⟩
  intro eq
  rw [basisInstrument_apply, basisInstrument_apply,
    send_on_proj reflect x j hjx.symm, send_on_proj (fun _ x => x) x j hjx.symm] at eq
  have h1 : proj (reflect j x) (reflect j x) (reflect j x) = 1 := by
    simp [proj, Matrix.single]
  have h0 : proj x (reflect j x) (reflect j x) = 0 := by
    simp [proj, Matrix.single, Ne.symm hrx]
  have e := congrArg (fun M : Mat d => M (reflect j x) (reflect j x)) eq
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, h1, h0,
    mul_one, mul_zero, zero_add] at e
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hb0 : ((b : ℂ)^2) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hb)
  have diff := mul_left_cancel₀ (div_ne_zero one_ne_zero hd0) e
  exact hb0 (by linear_combination diff)

end LowerInstrument



open scoped BigOperators ComplexOrder MatrixOrder

namespace LowerInstrument

variable {d : ℕ}

abbrev ChoiMat (d : ℕ) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

def choi (J : Mat d →ₗ[ℂ] Mat d) : ChoiMat d :=
  fun p q => J (Matrix.single p.2 q.2 1) p.1 q.1

def diagVec (h b : ℝ) (x : Fin d) (p : Fin d × Fin d) : ℂ :=
  if p.1=p.2 then amp h b x p.1 else 0

lemma amp_star (h b : ℝ) (x i : Fin d) : star (amp h b x i) = amp h b x i := by
  unfold amp
  split_ifs <;> simp

lemma send_single_off (r : Fin d → Fin d → Fin d) (x a c : Fin d) (ha : a ≠ c) :
    sendPart r x (Matrix.single a c 1) = 0 := by
  unfold sendPart
  refine Finset.sum_eq_zero fun j _ => ?_
  have hn : ¬(a=j ∧ c=j) := fun hy => ha (hy.1.trans hy.2.symm)
  by_cases he : x=j <;> simp [he, hn]

lemma send_single_diag (r : Fin d → Fin d → Fin d) (x a : Fin d) :
    sendPart r x (Matrix.single a a 1) = if x=a then 0 else proj (r a x) := by
  by_cases he : x=a
  · subst x
    rw [ite_eq_left (rfl : a = a)]
    unfold sendPart
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : a=j <;> simp [hj]
  · rw [ite_eq_right he]
    exact send_on_proj r x a he

lemma choi_send (r : Fin d → Fin d → Fin d) (x : Fin d)
    (p q : Fin d × Fin d) :
    sendPart r x (Matrix.single p.2 q.2 1) p.1 q.1 =
      Matrix.diagonal (fun z : Fin d × Fin d => if x ≠ z.2 ∧ z.1 = r z.2 x then (1 : ℂ) else 0) p q := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,c⟩ := q
  by_cases h : a=c
  · subst c
    rw [send_single_diag]
    by_cases hx : x=a
    · simp [hx, Matrix.diagonal_apply]
    · simp only [ite_eq_right hx, Matrix.diagonal_apply, proj, Matrix.single_apply, Prod.mk.injEq]
      by_cases he : i=j
      · subst j; simp [hx, eq_comm]
      · have hbad : ¬(r a x=i ∧ r a x=j) := fun hz => he (hz.1.symm.trans hz.2)
        simp [he, hbad]
  · rw [send_single_off r x a c h]
    simp [Prod.mk.injEq, h]

lemma choi_diag (h b : ℝ) (x : Fin d) (p q : Fin d × Fin d) :
    diagonalPart h b x (Matrix.single p.2 q.2 1) p.1 q.1 =
      Matrix.vecMulVec (diagVec h b x) (star (diagVec h b x)) p q := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,c⟩ := q
  rw [diagonalPart_apply]
  simp only [Matrix.single_apply, Matrix.vecMulVec_apply, Pi.star_apply, diagVec]
  by_cases hi : i=a <;> by_cases hj : j=c
  · subst a; subst c; simp [amp_star]
  · subst a; simp [hj, Ne.symm hj]
  · subst c; simp [hi, Ne.symm hi]
  · simp [hi, Ne.symm hi]

lemma basis_choi (r : Fin d → Fin d → Fin d) (h b : ℝ) (x : Fin d) :
    choi (basisInstrument r h b x) =
      (1/(d : ℝ)) • (Matrix.vecMulVec (diagVec h b x) (star (diagVec h b x)) +
        Matrix.diagonal (fun z : Fin d × Fin d =>
          if x ≠ z.2 ∧ z.1 = r z.2 x then ((b : ℂ)^2) else 0)) := by
  ext p q
  simp only [choi, basisInstrument_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    choi_send, choi_diag, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_natCast]
  simp only [Matrix.diagonal_apply]
  split_ifs <;> ring

lemma basisInstrument_cp (r : Fin d → Fin d → Fin d) (h b : ℝ) (x : Fin d) :
    (choi (basisInstrument r h b x)).PosSemidef := by
  rw [basis_choi]
  apply Matrix.PosSemidef.smul
  · apply (Matrix.posSemidef_vecMulVec_self_star _).add
    apply Matrix.PosSemidef.diagonal
    intro p
    change (0 : ℂ) ≤ if x ≠ p.2 ∧ p.1 = r p.2 x then (b : ℂ)^2 else 0
    split_ifs
    · rw [← Complex.ofReal_pow]
      exact Complex.zero_le_real.mpr (sq_nonneg b)
    · exact le_rfl
  · positivity

end LowerInstrument



open scoped BigOperators ComplexOrder MatrixOrder

namespace LowerInstrument

variable {d : ℕ} [NeZero d]

def monomial (k : Fin d) (phase : Fin d → ℂ) : Mat d :=
  fun row col => if row=k+col then phase col else 0

omit [NeZero d] in
lemma monomial_left (k : Fin d) (phase : Fin d → ℂ) (ρ : Mat d) (i j : Fin d) :
    (monomial k phase * ρ) (k+i) j = phase i * ρ i j := by
  rw [Matrix.mul_apply]
  unfold monomial
  refine Finset.sum_eq_single i ?_ ?_ |>.trans ?_
  · intro z _ hz
    have hn : k+i ≠ k+z := fun he => hz (add_left_cancel he).symm
    simp [hn]
  · simp
  · simp

omit [NeZero d] in
lemma monomial_conj (k : Fin d) (phase : Fin d → ℂ) (ρ : Mat d) (i j : Fin d) :
    (monomial k phase * ρ * (monomial k phase).conjTranspose) (k+i) (k+j) =
      phase i * ρ i j * star (phase j) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single j ?_ ?_ |>.trans ?_
  · intro z _ hz
    have hn : k+j ≠ k+z := fun he => hz (add_left_cancel he).symm
    simp [monomial, hn, Matrix.conjTranspose_apply]
  · simp
  · simp [monomial, Matrix.conjTranspose_apply, monomial_left]

omit [NeZero d] in
lemma amp_shift (h b : ℝ) (k x i : Fin d) : amp h b (k+x) (k+i) = amp h b x i := by
  simp [amp]

omit [NeZero d] in
lemma sendPart_apply (r : Fin d → Fin d → Fin d) (x : Fin d) (ρ : Mat d) (i j : Fin d) :
    sendPart r x ρ i j = ∑ a : Fin d,
      if x=a then 0 else if r a x=i ∧ r a x=j then ρ a a else 0 := by
  unfold sendPart
  rw [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hx : x=a
  · simp [hx]
  · simp only [ite_eq_right hx, Matrix.smul_apply, smul_eq_mul, proj, Matrix.single_apply]
    split_ifs <;> simp

lemma sendPart_shift (r : Fin d → Fin d → Fin d)
    (hr : ∀ j x k, r (k+j) (k+x) = k+r j x)
    (k x : Fin d) (phase : Fin d → ℂ) (hp : ∀ i, phase i * star (phase i)=1)
    (ρ : Mat d) (i j : Fin d) :
    sendPart r (k+x) (monomial k phase * ρ * (monomial k phase).conjTranspose) (k+i) (k+j) =
      sendPart r x ρ i j := by
  simp only [sendPart_apply]
  let e : Fin d ≃ Fin d := Equiv.addLeft k
  symm
  apply Fintype.sum_equiv e
  intro a
  change (if x=a then 0 else if r a x=i ∧ r a x=j then ρ a a else 0) =
    (if k+x=k+a then 0 else if r (k+a) (k+x)=k+i ∧ r (k+a) (k+x)=k+j then
      (monomial k phase * ρ * (monomial k phase).conjTranspose) (k+a) (k+a) else 0)
  rw [hr, monomial_conj]
  have hh : phase a * ρ a a * star (phase a) = ρ a a := by
    calc _ = (phase a * star (phase a))*ρ a a := by ring
         _ = _ := by rw [hp, one_mul]
  rw [hh]
  simp

omit [NeZero d] in
lemma sendPart_offdiag (r : Fin d → Fin d → Fin d) (x : Fin d) (ρ : Mat d)
    (i j : Fin d) (hn : i ≠ j) : sendPart r x ρ i j = 0 := by
  rw [sendPart_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h : ¬ (r a x=i ∧ r a x=j) := fun ha => hn (ha.1.symm.trans ha.2)
  by_cases hx : x=a <;> simp [hx, h]

lemma basis_covariance (r : Fin d → Fin d → Fin d)
    (hr : ∀ j x k, r (k+j) (k+x) = k+r j x)
    (h b : ℝ) (k x : Fin d) (phase : Fin d → ℂ) (hp : ∀ i, phase i * star (phase i)=1)
    (ρ : Mat d) :
    monomial k phase * basisInstrument r h b x ρ * (monomial k phase).conjTranspose =
      basisInstrument r h b (k+x) (monomial k phase * ρ * (monomial k phase).conjTranspose) := by
  ext u v
  obtain ⟨i, hi⟩ := (Equiv.addLeft k).surjective u
  obtain ⟨j, hj⟩ := (Equiv.addLeft k).surjective v
  change k+i=u at hi
  change k+j=v at hj
  rw [← hi, ← hj, monomial_conj, basisInstrument_apply, basisInstrument_apply]
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, diagonalPart_apply,
    amp_shift, monomial_conj, sendPart_shift r hr k x phase hp ρ i j]
  by_cases he : i=j
  · subst j
    have hx := hp i
    have hρ : phase i * ρ i i * star (phase i) = ρ i i := by
      calc _ = (phase i * star (phase i)) * ρ i i := by ring
           _ = _ := by rw [hx, one_mul]
    rw [hρ]
    calc _ = (phase i * star (phase i)) *
        ((1/(d : ℂ))*((b^2 : ℂ)*sendPart r x ρ i i + amp h b x i * ρ i i * amp h b x i)) := by ring
         _ = _ := by rw [hx, one_mul]
  · rw [sendPart_offdiag r x ρ i j he]
    ring

end LowerInstrument




open scoped BigOperators ComplexOrder MatrixOrder

namespace LowerInstrument

noncomputable def omega (d : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))

lemma omega_unit (d : ℕ) : omega d * star (omega d) = 1 := by
  let z : ℂ := 2 * (Real.pi : ℂ) * Complex.I / (d : ℂ)
  have hz : star z = -z := by
    dsimp [z]
    have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := map_ofNat _ _
    simp [map_mul, div_eq_mul_inv, h2]
  change Complex.exp z * star (Complex.exp z) = 1
  have hc : star (Complex.exp z) = Complex.exp (star z) := (Complex.exp_conj z).symm
  rw [hc, ← Complex.exp_add, hz, add_neg_cancel, Complex.exp_zero]

lemma phase_unit (d : ℕ) (l i : Fin d) :
    omega d ^ (l.val*i.val) * star (omega d ^ (l.val*i.val)) = 1 := by
  rw [star_pow, ← mul_pow, omega_unit, one_pow]

lemma standard_weyl_covariance {d : ℕ} [NeZero d] (r : Fin d → Fin d → Fin d)
    (hr : ∀ j x k, r (k+j) (k+x) = k+r j x)
    (h b : ℝ) (k l x : Fin d) (ρ : Mat d) :
    let W := monomial k (fun z => omega d ^ (l.val*z.val))
    W * basisInstrument r h b x ρ * W.conjTranspose =
      basisInstrument r h b (k+x) (W * ρ * W.conjTranspose) := by
  exact basis_covariance r hr h b k x _ (phase_unit d l) ρ

end LowerInstrument



open scoped BigOperators ComplexOrder MatrixOrder

namespace LowerInstrument

variable {d : ℕ}

def conjugate (V ρ : Mat d) : Mat d := V * ρ * V.conjTranspose

lemma conjugate_add (V ρ σ : Mat d) : conjugate V (ρ+σ)=conjugate V ρ+conjugate V σ := by
  simp [conjugate, Matrix.mul_add, Matrix.add_mul]

lemma conjugate_smul (V ρ : Mat d) (c : ℂ) : conjugate V (c•ρ)=c•conjugate V ρ := by
  simp [conjugate]

lemma conjugate_sum {ι : Type} [Fintype ι] (V : Mat d) (A : ι → Mat d) :
    conjugate V (∑ i, A i)=∑ i, conjugate V (A i) := by
  simp [conjugate, Matrix.mul_sum, Matrix.sum_mul]

lemma conjugate_comp (V W ρ : Mat d) : conjugate V (conjugate W ρ)=conjugate (V*W) ρ := by
  simp [conjugate, Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma conjugate_one (ρ : Mat d) : conjugate 1 ρ=ρ := by simp [conjugate]

lemma unitary_left (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (U : Mat d).conjTranspose * (U : Mat d) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.2

lemma unitary_right (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (U : Mat d) * (U : Mat d).conjTranspose = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.2

lemma conjugate_inv_forward (U : Matrix.unitaryGroup (Fin d) ℂ) (ρ : Mat d) :
    conjugate (U : Mat d).conjTranspose (conjugate (U : Mat d) ρ) = ρ := by
  rw [conjugate_comp, unitary_left, conjugate_one]

lemma conjugate_forward_inv (U : Matrix.unitaryGroup (Fin d) ℂ) (ρ : Mat d) :
    conjugate (U : Mat d) (conjugate (U : Mat d).conjTranspose ρ) = ρ := by
  rw [conjugate_comp, unitary_right, conjugate_one]

lemma conjugate_trace (V ρ : Mat d) (h : V.conjTranspose*V=1) :
    Matrix.trace (conjugate V ρ)=Matrix.trace ρ := by
  unfold conjugate
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc V.conjTranspose V ρ, h, Matrix.one_mul]

noncomputable def transport (V : Mat d) (J : Mat d →ₗ[ℂ] Mat d) : Mat d →ₗ[ℂ] Mat d where
  toFun ρ := conjugate V (J (conjugate V.conjTranspose ρ))
  map_add' ρ σ := by simp only [conjugate_add, map_add]
  map_smul' c ρ := by simp only [conjugate_smul, map_smul, RingHom.id_apply]

lemma transport_apply (V : Mat d) (J : Mat d →ₗ[ℂ] Mat d) (ρ : Mat d) :
    transport V J ρ = conjugate V (J (conjugate V.conjTranspose ρ)) := rfl

lemma transport_on_basis (U : Matrix.unitaryGroup (Fin d) ℂ) (J : Mat d →ₗ[ℂ] Mat d) (ρ : Mat d) :
    transport (U : Mat d) J (conjugate (U : Mat d) ρ) = conjugate (U : Mat d) (J ρ) := by
  rw [transport_apply, conjugate_inv_forward]

lemma transport_nonunique (U : Matrix.unitaryGroup (Fin d) ℂ) (J K : Mat d →ₗ[ℂ] Mat d)
    (ρ : Mat d) (hn : J ρ ≠ K ρ) :
    transport (U : Mat d) J (conjugate (U : Mat d) ρ) ≠
      transport (U : Mat d) K (conjugate (U : Mat d) ρ) := by
  intro he
  rw [transport_on_basis, transport_on_basis] at he
  apply hn
  have e := congrArg (conjugate (U : Mat d).conjTranspose) he
  simpa only [conjugate_inv_forward] using e

end LowerInstrument



open scoped BigOperators ComplexOrder MatrixOrder

namespace LowerInstrument

variable {d : ℕ}

lemma conjugate_unitary_one (U : Matrix.unitaryGroup (Fin d) ℂ) :
    conjugate (U : Mat d) 1 = 1 := by
  simp only [conjugate, Matrix.mul_one, unitary_right]

lemma inverse_trace (U : Matrix.unitaryGroup (Fin d) ℂ) (ρ : Mat d) :
    Matrix.trace (conjugate (U : Mat d).conjTranspose ρ) = Matrix.trace ρ := by
  apply conjugate_trace
  rw [Matrix.conjTranspose_conjTranspose, unitary_right]

lemma input_proj_trace (U : Matrix.unitaryGroup (Fin d) ℂ) (ρ : Mat d) (x : Fin d) :
    Matrix.trace (ρ * conjugate (U : Mat d) (proj x)) =
      conjugate (U : Mat d).conjTranspose ρ x x := by
  unfold conjugate
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, Matrix.conjTranspose_conjTranspose]
  rw [proj, Matrix.trace_mul_single]
  simp [Matrix.mul_assoc]

lemma lifted_channel (U : Matrix.unitaryGroup (Fin d) ℂ) (hd : 0 < d)
    (r : Fin d → Fin d → Fin d)
    (hr : ∀ j, (∑ x : Fin d, if x=j then 0 else proj (r j x)) = 1-proj j)
    (h b : ℝ) (ρ : Mat d) :
    (∑ x : Fin d, transport (U : Mat d) (basisInstrument r h b x) ρ) =
      ((h^2 : ℂ)-2*(h : ℂ)*b/(d : ℂ)) • ρ +
      ((b^2 : ℂ)/(d : ℂ)*Matrix.trace ρ) • (1 : Mat d) := by
  simp_rw [transport_apply]
  rw [← conjugate_sum, basis_channel hd r hr, conjugate_add, conjugate_smul,
    conjugate_smul, conjugate_forward_inv, conjugate_unitary_one, inverse_trace]

lemma lifted_trace (U : Matrix.unitaryGroup (Fin d) ℂ)
    (r : Fin d → Fin d → Fin d) (h b : ℝ) (x : Fin d) (ρ : Mat d) :
    Matrix.trace (transport (U : Mat d) (basisInstrument r h b x) ρ) =
      (1/(d : ℂ))*(((b^2 : ℂ)+h^2)*Matrix.trace ρ -
        2*(h : ℂ)*b*Matrix.trace (ρ * conjugate (U : Mat d) (proj x))) := by
  rw [transport_apply, conjugate_trace _ _ (unitary_left U), trace_basis,
    inverse_trace, input_proj_trace]

lemma conjugate_unitary_assoc (U : Matrix.unitaryGroup (Fin d) ℂ) (M σ : Mat d) :
    conjugate (conjugate (U : Mat d) M) (conjugate (U : Mat d) σ) =
      conjugate (U : Mat d) (conjugate M σ) := by
  rw [conjugate_comp, conjugate_comp]
  congr 1
  unfold conjugate
  rw [Matrix.mul_assoc, Matrix.mul_assoc, unitary_left, Matrix.mul_one]

lemma lifted_covariance [NeZero d] (U : Matrix.unitaryGroup (Fin d) ℂ)
    (r : Fin d → Fin d → Fin d)
    (hr : ∀ j x k, r (k+j) (k+x) = k+r j x)
    (h b : ℝ) (k l x : Fin d) (ρ : Mat d) :
    let W := conjugate (U : Mat d) (monomial k (fun z => omega d ^ (l.val*z.val)))
    conjugate W (transport (U : Mat d) (basisInstrument r h b x) ρ) =
      transport (U : Mat d) (basisInstrument r h b (k+x)) (conjugate W ρ) := by
  dsimp only
  let M := monomial k (fun z => omega d ^ (l.val*z.val))
  let σ := conjugate (U : Mat d).conjTranspose ρ
  have hρ : conjugate (U : Mat d) σ = ρ := conjugate_forward_inv U ρ
  rw [← hρ, transport_on_basis, conjugate_unitary_assoc, conjugate_unitary_assoc,
    transport_on_basis]
  congr 1
  exact standard_weyl_covariance r hr h b k l x σ

end LowerInstrument



open scoped BigOperators ComplexOrder MatrixOrder

namespace LowerInstrument

variable {d : ℕ}

lemma single_conjugate (i j : Fin d) (ρ : Mat d) :
    conjugate (Matrix.single i j (1:ℂ)) ρ = ρ j j • proj i := by
  unfold conjugate proj
  have ht : (Matrix.single i j (1:ℂ)).conjTranspose = Matrix.single j i 1 := by
    ext a b
    simp [Matrix.conjTranspose_apply, Matrix.single_apply, and_comm]
  rw [ht, Matrix.single_mul_mul_single, one_mul, mul_one]
  ext a b
  by_cases ha : a=i <;> by_cases hb : b=i <;>
    simp [Matrix.single_apply, ha, hb]

lemma diagonal_conjugate (h b : ℝ) (x : Fin d) (ρ : Mat d) :
    diagonalPart h b x ρ = conjugate (Matrix.diagonal (amp h b x)) ρ := by
  have ht : (Matrix.diagonal (amp h b x)).conjTranspose = Matrix.diagonal (amp h b x) := by
    ext i j
    by_cases he : i=j
    · subst j; simp [Matrix.conjTranspose_apply, amp_star]
    · simp [Matrix.conjTranspose_apply, he, Ne.symm he]
  rw [conjugate, ht, diagonalPart]

lemma basis_kraus (r : Fin d → Fin d → Fin d) (h b : ℝ) (x : Fin d) (ρ : Mat d) :
    basisInstrument r h b x ρ = (1/(d : ℂ)) • ((b^2 : ℂ) •
      (∑ j : Fin d, if x=j then 0 else conjugate (Matrix.single (r j x) j (1:ℂ)) ρ) +
      conjugate (Matrix.diagonal (amp h b x)) ρ) := by
  simp only [basisInstrument_apply, sendPart, single_conjugate, diagonal_conjugate]

lemma move_conjugation (V K ρ : Mat d) :
    conjugate V (conjugate K (conjugate V.conjTranspose ρ)) =
      conjugate (V*K*V.conjTranspose) ρ := by
  rw [conjugate_comp, conjugate_comp]

lemma transported_kraus (V : Mat d) (r : Fin d → Fin d → Fin d) (h b : ℝ) (x : Fin d) (ρ : Mat d) :
    transport V (basisInstrument r h b x) ρ = (1/(d : ℂ)) • ((b^2 : ℂ) •
      (∑ j : Fin d, if x=j then 0 else conjugate (conjugate V (Matrix.single (r j x) j (1:ℂ))) ρ) +
      conjugate (conjugate V (Matrix.diagonal (amp h b x))) ρ) := by
  rw [transport_apply, basis_kraus, conjugate_smul, conjugate_add, conjugate_smul,
    conjugate_sum, move_conjugation]
  unfold conjugate at *
  congr 3
  apply Finset.sum_congr rfl
  intro j _
  by_cases hx : x=j
  · simp [hx]
  · simp [hx, Matrix.mul_assoc, Matrix.conjTranspose_mul]

lemma conj_choi_apply (K : Mat d) (p q : Fin d × Fin d) :
    conjugate K (Matrix.single p.2 q.2 (1:ℂ)) p.1 q.1 =
      K p.1 p.2 * star (K q.1 q.2) := by
  obtain ⟨i,a⟩ := p
  obtain ⟨j,c⟩ := q
  change (K * Matrix.single a c (1:ℂ) * K.conjTranspose) i j = K i a * star (K j c)
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single c ?_ ?_ |>.trans ?_
  · intro z _ hz
    rw [Matrix.mul_single_apply_of_ne (1:ℂ) a c i z hz K]
    simp
  · simp
  · rw [Matrix.mul_single_apply_same]
    simp [Matrix.conjTranspose_apply]

lemma kraus_choi_formula (V : Mat d) (r : Fin d → Fin d → Fin d) (h b : ℝ) (x : Fin d) :
    choi (transport V (basisInstrument r h b x)) =
      (1/(d : ℝ)) • (b^2 • (∑ j : Fin d, if x=j then 0 else
        let v : Fin d × Fin d → ℂ := fun p => conjugate V (Matrix.single (r j x) j 1) p.1 p.2
        Matrix.vecMulVec v (star v)) +
        let v : Fin d × Fin d → ℂ := fun p => conjugate V (Matrix.diagonal (amp h b x)) p.1 p.2
        Matrix.vecMulVec v (star v)) := by
  ext p q
  simp only [choi, transported_kraus, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast,
    Complex.ofReal_pow, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply, conj_choi_apply]
  congr 3
  apply Finset.sum_congr rfl
  intro j _
  by_cases hx : x=j <;> simp [hx, conj_choi_apply, Matrix.vecMulVec_apply, Pi.star_apply]

lemma lifted_cp (V : Mat d) (r : Fin d → Fin d → Fin d) (h b : ℝ) (x : Fin d) :
    (choi (transport V (basisInstrument r h b x))).PosSemidef := by
  rw [kraus_choi_formula]
  apply Matrix.PosSemidef.smul
  · apply Matrix.PosSemidef.add
    · apply Matrix.PosSemidef.smul
      · apply Matrix.posSemidef_sum
        intro j _
        split_ifs
        · exact Matrix.PosSemidef.zero
        · exact Matrix.posSemidef_vecMulVec_self_star _
      · exact sq_nonneg b
    · exact Matrix.posSemidef_vecMulVec_self_star _
  · positivity

end LowerInstrument



open scoped BigOperators ComplexOrder MatrixOrder

namespace LowerInstrument

variable {d : ℕ}

lemma send_identity (x : Fin d) (ρ : Mat d) :
    sendPart (fun _ x => x) x ρ = (Matrix.trace ρ-ρ x x) • proj x := by
  unfold sendPart
  have he (j : Fin d) : (if x=j then 0 else ρ j j • proj x) =
      (if x=j then 0 else ρ j j) • proj x := by
    by_cases h : x=j <;> simp [h]
  simp_rw [he, ← Finset.sum_smul]
  have h : (∑ j : Fin d, if x=j then 0 else ρ j j) = Matrix.trace ρ-ρ x x := by
    have h' := sendPart_trace (fun _ x => x) x ρ
    rw [sendPart, Matrix.trace_sum] at h'
    have hh (j : Fin d) : Matrix.trace (if x=j then (0:Mat d) else ρ j j • proj x) =
        if x=j then 0 else ρ j j := by
      by_cases e : x=j <;> simp [e, Matrix.trace_smul, proj_trace]
    simp_rw [hh] at h'
    exact h'
  rw [h]

lemma diagonal_as_proj (h b : ℝ) (x : Fin d) :
    Matrix.diagonal (amp h b x) = (h : ℂ) • (1:Mat d) - (b:ℂ) • proj x := by
  ext i j
  by_cases he : i=j
  · subst j
    by_cases hx : i=x <;> simp [amp, proj, hx, Ne.symm]
  · have hn : ¬(x=i ∧ x=j) := fun heq => he (heq.1.symm.trans heq.2)
    simp [proj, he, hn]

lemma formula_lifted (U : Matrix.unitaryGroup (Fin d) ℂ) (h b : ℝ) (x : Fin d) (ρ : Mat d) :
    let Q := conjugate (U : Mat d) (proj x)
    let A := (h : ℂ) • (1:Mat d) - (b:ℂ) • Q
    transport (U : Mat d) (basisInstrument (fun _ x => x) h b x) ρ =
      (1/(d : ℂ)) • (((b^2 : ℂ)*Matrix.trace (ρ*(1-Q))) • Q + A*ρ*A) := by
  dsimp only
  rw [transport_apply, basisInstrument_apply, conjugate_smul, conjugate_add, conjugate_smul,
    send_identity, conjugate_smul, inverse_trace, ← input_proj_trace,
    diagonal_conjugate, move_conjugation]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
  have hA : conjugate (U : Mat d) (Matrix.diagonal (amp h b x)) =
      (h : ℂ) • (1:Mat d) - (b:ℂ) • conjugate (U : Mat d) (proj x) := by
    rw [diagonal_as_proj]
    simp [conjugate, Matrix.mul_sub, Matrix.sub_mul, unitary_right]
  have hherm : (conjugate (U : Mat d) (Matrix.diagonal (amp h b x))).conjTranspose =
      conjugate (U : Mat d) (Matrix.diagonal (amp h b x)) := by
    unfold conjugate
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hd : (Matrix.diagonal (amp h b x)).conjTranspose = Matrix.diagonal (amp h b x) := by
      ext i j
      by_cases he : i=j
      · subst j; simp [Matrix.conjTranspose_apply, amp_star]
      · simp [Matrix.conjTranspose_apply, he, Ne.symm he]
    rw [hd, Matrix.mul_assoc]
  change _ = (1/(d : ℂ)) • (((b^2 : ℂ)*
    (Matrix.trace ρ - Matrix.trace (ρ*conjugate (U : Mat d) (proj x)))) •
      conjugate (U : Mat d) (proj x) + _)
  rw [smul_smul]
  change (1/(d : ℂ)) • (_ + conjugate (conjugate (U : Mat d) (Matrix.diagonal (amp h b x))) ρ) = _
  unfold conjugate at hherm ⊢
  rw [hherm]
  change (1/(d : ℂ)) • (_ + conjugate (U : Mat d) (Matrix.diagonal (amp h b x)) * ρ *
    conjugate (U : Mat d) (Matrix.diagonal (amp h b x))) = _
  rw [hA]
  rfl

end LowerInstrument



open scoped BigOperators ComplexOrder MatrixOrder

namespace LowerInstrument

variable {d : ℕ}

noncomputable def lowB (t : ℝ) := Real.sqrt (1-t)
noncomputable def lowA (d : ℕ) (t : ℝ) :=
  (Real.sqrt (1+((d:ℝ)^2-1)*t)-lowB t)/(d:ℝ)
noncomputable def lowH (d : ℕ) (t : ℝ) := lowA d t+2*lowB t/(d:ℝ)
noncomputable def lowS (d : ℕ) (t : ℝ) :=
  -2*(1-t+Real.sqrt ((1-(d:ℝ)^2)*t^2+((d:ℝ)^2-2)*t+1))/(d:ℝ)^2

def Q (U : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d) := conjugate (U:Mat d) (proj x)

noncomputable def lowerA (U : Matrix.unitaryGroup (Fin d) ℂ) (t : ℝ) (x : Fin d) :=
  (lowH d t : ℂ) • (1:Mat d) - (lowB t:ℂ) • Q U x

noncomputable def lowerJ (U : Matrix.unitaryGroup (Fin d) ℂ) (t : ℝ)
    (r : Fin d → Fin d → Fin d) (x : Fin d) : Mat d →ₗ[ℂ] Mat d :=
  transport (U:Mat d) (basisInstrument r (lowH d t) (lowB t) x)

def joint (U : Matrix.unitaryGroup (Fin d) ℂ) (t : ℝ)
    (J : Fin d → Mat d →ₗ[ℂ] Mat d) : Prop :=
  (∀ x, (choi (J x)).PosSemidef) ∧
  (∀ ρ, (∑ x : Fin d, J x ρ) = (t:ℂ) • ρ +
    ((((1-t)/(d:ℝ):ℝ):ℂ)*Matrix.trace ρ) • (1:Mat d)) ∧
  (∀ x ρ, Matrix.trace (J x ρ) = Matrix.trace (ρ * ((lowS d t:ℂ) • Q U x +
    (((1-lowS d t)/(d:ℝ):ℝ):ℂ) • (1:Mat d))))

noncomputable def W (U : Matrix.unitaryGroup (Fin d) ℂ) (k l : Fin d) : Mat d :=
  conjugate (U:Mat d) (monomial k (fun z => omega d^(l.val*z.val)))

def covariant (U : Matrix.unitaryGroup (Fin d) ℂ) (J : Fin d → Mat d →ₗ[ℂ] Mat d) : Prop :=
  ∀ k l x ρ, W U k l * J x ρ * (W U k l).conjTranspose =
    J (k+x) (W U k l * ρ * (W U k l).conjTranspose)

def agrees (U : Matrix.unitaryGroup (Fin d) ℂ) (t : ℝ) (J : Fin d → Mat d →ₗ[ℂ] Mat d) : Prop :=
  ∀ x ρ, J x ρ = (1/(d:ℂ)) •
    (((((lowB t)^2:ℝ):ℂ)*Matrix.trace (ρ*(1-Q U x))) • Q U x +
      lowerA U t x * ρ * lowerA U t x)

lemma lifted_joint (hd : 2 ≤ d) (U : Matrix.unitaryGroup (Fin d) ℂ) {t : ℝ}
    (htl : -1 / ((d : ℝ)^2-1) ≤ t) (htu : t ≤ 1)
    (r : Fin d → Fin d → Fin d)
    (hr : ∀ j, (∑ x : Fin d, if x=j then 0 else proj (r j x)) = 1-proj j) :
    joint U t (lowerJ U t r) := by
  obtain ⟨hb, hH, hs, hh⟩ := scalar_identities hd htl htu
  change (lowB t)^2 = 1-t at hb
  change (lowH d t)^2-2*lowH d t*lowB t/(d:ℝ) = t at hH
  change lowS d t = -2*lowH d t*lowB t/(d:ℝ) at hs
  change (lowB t)^2+(lowH d t)^2 = 1-lowS d t at hh
  have hbC : ((lowB t:ℂ)^2)=1-(t:ℂ) := by exact_mod_cast hb
  have hHC : ((lowH d t:ℂ)^2)-2*(lowH d t:ℂ)*(lowB t:ℂ)/(d:ℂ)=(t:ℂ) := by exact_mod_cast hH
  have hsC : (lowS d t:ℂ) = -2*(lowH d t:ℂ)*(lowB t:ℂ)/(d:ℂ) := by exact_mod_cast hs
  have hhC : (lowB t:ℂ)^2+(lowH d t:ℂ)^2 = 1-(lowS d t:ℂ) := by exact_mod_cast hh
  refine ⟨fun x => lifted_cp _ _ _ _ x, ?_, ?_⟩
  · intro ρ
    unfold lowerJ
    rw [lifted_channel U (by omega) r hr, hHC, hbC]
    push_cast
    rfl
  · intro x ρ
    unfold lowerJ
    rw [lifted_trace, hhC]
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.mul_one]
    change _ = (lowS d t:ℂ)*Matrix.trace (ρ*Q U x) + _
    unfold Q
    push_cast
    rw [hsC]
    ring

lemma lifted_covariant (hd : 2 ≤ d) (U : Matrix.unitaryGroup (Fin d) ℂ) (t : ℝ)
    (r : Fin d → Fin d → Fin d) (hr : ∀ j x k, r (k+j) (k+x) = k+r j x) :
    covariant U (lowerJ U t r) := by
  let _ : NeZero d := ⟨by omega⟩
  intro k l x ρ
  exact lifted_covariance U r hr (lowH d t) (lowB t) k l x ρ

lemma displayed_agrees (U : Matrix.unitaryGroup (Fin d) ℂ) (t : ℝ) :
    agrees U t (lowerJ U t (fun _ x => x)) := by
  intro x ρ
  have h := formula_lifted U (lowH d t) (lowB t) x ρ
  simpa only [Q, lowerJ, lowerA, Complex.ofReal_pow] using h

end LowerInstrument



open scoped BigOperators ComplexOrder MatrixOrder

namespace LowerInstrument

variable {d : ℕ}

lemma displayed_exists (hd : 2 ≤ d) (U : Matrix.unitaryGroup (Fin d) ℂ) {t : ℝ}
    (htl : -1/((d:ℝ)^2-1) ≤ t) (htu : t ≤ 1) :
    ∃ J, joint U t J ∧ covariant U J ∧ agrees U t J := by
  refine ⟨lowerJ U t (fun _ x => x), lifted_joint hd U htl htu _ proj_exclude,
    lifted_covariant hd U t _ (fun _ _ _ => rfl), displayed_agrees U t⟩

lemma lower_nonunique (hd : 3 ≤ d) (U : Matrix.unitaryGroup (Fin d) ℂ) {t : ℝ}
    (htl : -1/((d:ℝ)^2-1) ≤ t) (htu : t < 1) :
    ∃ J, joint U t J ∧ covariant U J ∧ ¬agrees U t J := by
  let _ : NeZero d := ⟨by omega⟩
  let J := lowerJ U t reflect
  refine ⟨J, lifted_joint (by omega) U htl htu.le reflect standard_reflected_sum,
    lifted_covariant (by omega) U t reflect reflect_shift, ?_⟩
  have hb : lowB t ≠ 0 := Real.sqrt_ne_zero'.mpr (sub_pos.mpr htu)
  obtain ⟨x, ρ, hn⟩ := different_reflection hd (h := lowH d t) hb
  intro h
  have eq := (h x (conjugate (U:Mat d) ρ)).trans
    ((displayed_agrees U t x (conjugate (U:Mat d) ρ))).symm
  exact transport_nonunique U _ _ ρ hn eq

lemma unique_only_if (hd : 2 ≤ d) (U : Matrix.unitaryGroup (Fin d) ℂ) {t : ℝ}
    (htl : -1/((d:ℝ)^2-1) ≤ t) (htu : t ≤ 1)
    (hu : ∀ J, joint U t J → covariant U J → agrees U t J) : d=2 ∨ t=1 := by
  by_contra h
  push Not at h
  obtain ⟨J, hj, hc, hn⟩ := lower_nonunique (by omega) U htl (lt_of_le_of_ne htu h.2)
  exact hn (hu J hj hc)

end LowerInstrument



open scoped BigOperators ComplexOrder MatrixOrder

namespace LowerInstrument

variable {d : ℕ}

lemma conjugate_mul_unitary (U : Matrix.unitaryGroup (Fin d) ℂ) (A B : Mat d) :
    conjugate (U:Mat d) A * conjugate (U:Mat d) B = conjugate (U:Mat d) (A*B) := by
  unfold conjugate
  calc _ = (U:Mat d)*A*((U:Mat d).conjTranspose*(U:Mat d))*B*(U:Mat d).conjTranspose := by
         simp only [Matrix.mul_assoc]
       _ = _ := by rw [unitary_left, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma Q_sandwich (U : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d) (ρ : Mat d) :
    Q U x * ρ * Q U x = Matrix.trace (ρ*Q U x) • Q U x := by
  unfold Q
  rw [input_proj_trace]
  let σ := conjugate (U:Mat d).conjTranspose ρ
  have he : conjugate (U:Mat d) σ = ρ := conjugate_forward_inv U ρ
  change conjugate (U:Mat d) (proj x) * ρ * conjugate (U:Mat d) (proj x) =
    σ x x • conjugate (U:Mat d) (proj x)
  rw [← he, conjugate_mul_unitary, conjugate_mul_unitary]
  have h : proj x * σ * proj x = σ x x • proj x := by
    unfold proj
    rw [Matrix.single_mul_mul_single, one_mul, mul_one]
    ext i j
    by_cases hi : i=x <;> by_cases hj : j=x <;> simp [Matrix.single_apply, hi, hj]
  rw [h, conjugate_smul]

def other (x : Fin 2) : Fin 2 := x+1

lemma other_involution (x : Fin 2) : other (other x)=x := by fin_cases x <;> decide

lemma proj_other (x : Fin 2) : proj (other x) = 1-proj x := by
  fin_cases x <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [other, proj, Matrix.single_apply, Matrix.one_apply]

lemma Q_other (U : Matrix.unitaryGroup (Fin 2) ℂ) (x : Fin 2) : Q U (other x) = 1-Q U x := by
  unfold Q
  rw [proj_other]
  unfold conjugate
  simp [Matrix.mul_sub, Matrix.sub_mul, unitary_right]

lemma low_one (hd : 2 ≤ d) : lowB 1=0 ∧ lowH d 1=1 ∧ lowS d 1=0 := by
  have dd : (d:ℝ) ≠ 0 := by exact_mod_cast (show d≠0 by omega)
  have ha : lowA d 1=1 := by
    unfold lowA lowB
    have h : 1+((d:ℝ)^2-1)*1=(d:ℝ)^2 := by ring
    rw [h, Real.sqrt_sq (Nat.cast_nonneg d)]
    simp [dd]
  have hb : lowB 1=0 := by simp [lowB]
  refine ⟨hb, ?_, ?_⟩
  · simp [lowH, ha, hb]
  · unfold lowS
    have h : (1-(d:ℝ)^2)*1^2+((d:ℝ)^2-2)*1+1=0 := by ring
    rw [h]
    norm_num

end LowerInstrument



open scoped BigOperators ComplexOrder MatrixOrder

namespace LowerInstrument
open D5.S3.Quantum.Foundation.FiniteKrausChannel
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf
open D5.S3.Quantum.QuantumChannels.TracePreservingEigenvalueBound (depolarized)
open D5.S3.Quantum.Measurement.DeferredInstrumentUniqueness (It Qs Itilde sMax a2 b result)

variable {d : ℕ}

lemma upper_channel (t : ℝ) (ρ : Mat d) : It t ρ = (t:ℂ) • ρ +
    ((((1-t)/(d:ℝ):ℝ):ℂ)*Matrix.trace ρ) • (1:Mat d) := by
  ext i j
  simp [It, depolarized, LinearMap.smulRight_apply, Matrix.traceLinearMap_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply]

lemma upper_after_relabel (hd : 2 ≤ d) (U : Matrix.unitaryGroup (Fin d) ℂ) {t : ℝ}
    (htl : -1/((d:ℝ)^2-1) ≤ t) (htu : t ≤ 1)
    (J : Fin d → Mat d →ₗ[ℂ] Mat d) (hj : joint U t J)
    (e : Fin d ≃ Fin d)
    (hm : ∀ x, Qs U (sMax d t) x = (lowS d t:ℂ) • Q U (e x) +
      (((1-lowS d t)/(d:ℝ):ℝ):ℂ) • (1:Mat d)) :
    ∀ x, J (e x) = Itilde U t x := by
  let J' := fun x => J (e x)
  have hcp : ∀ x, MatrixMap.IsCompletelyPositive (J' x) := by
    intro x
    apply (MatrixMap.choi_PSD_iff_CP_map _).2
    exact hj.1 (e x)
  have hsum : ∑ x, J' x = It t := by
    apply LinearMap.ext
    intro ρ
    simp only [LinearMap.sum_apply, J']
    have he : (∑ x, J (e x) ρ) = ∑ x, J x ρ :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [he, hj.2.1, upper_channel]
  have htrace : ∀ x ρ, Matrix.trace (J' x ρ) = Matrix.trace (ρ * Qs U (sMax d t) x) := by
    intro x ρ
    rw [hm]
    exact hj.2.2 (e x) ρ
  exact (result d hd U t htl htu J').1 ⟨hcp, hsum, htrace⟩

lemma upper_parameters_one (hd : 2 ≤ d) : b 1 = 0 ∧ a2 d 1 = 1 ∧ sMax d 1=0 := by
  have dd : (d:ℝ) ≠ 0 := by exact_mod_cast (show d≠0 by omega)
  have ha : a2 d 1=1 := by
    unfold a2
    have h : 1*((d:ℝ)^2-1)+1=(d:ℝ)^2 := by ring
    rw [h, Real.sqrt_sq (Nat.cast_nonneg d)]
    simp [dd]
  have hs : sMax d 1=0 := by
    unfold sMax
    have h : (1-(d:ℝ)^2)*1^2+((d:ℝ)^2-2)*1+1=0 := by ring
    rw [h]
    norm_num
  exact ⟨by simp [b], ha, hs⟩

lemma unique_at_one (hd : 2 ≤ d) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (J : Fin d → Mat d →ₗ[ℂ] Mat d) (hj : joint U 1 J) : agrees U 1 J := by
  obtain ⟨hb, hh, hs⟩ := low_one hd
  obtain ⟨hub, hua, hus⟩ := upper_parameters_one hd
  have hden : 0 < (d:ℝ)^2-1 := by
    have h : (2:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith
  have htl : -1/((d:ℝ)^2-1) ≤ (1:ℝ) := le_trans (div_nonpos_of_nonpos_of_nonneg (by norm_num) hden.le) (by norm_num)
  have hup := upper_after_relabel hd U htl le_rfl J hj (Equiv.refl _) (by
    intro x
    simp [Qs, hus, hs])
  intro x ρ
  have he := congrArg (fun M : Mat d →ₗ[ℂ] Mat d => M ρ) (hup x)
  change J x ρ = _ at he
  rw [he]
  simp [Itilde, hub, hua, hb, hh, lowerA]

lemma upper_s_two (t : ℝ) : sMax 2 t = -lowS 2 t := by
  norm_num [sMax, lowS]
  ring

lemma upper_a_eq (d : ℕ) (t : ℝ) : a2 d t = lowA d t := by
  unfold a2 lowA lowB
  rw [mul_comm t, add_comm (1:ℝ)]

lemma upper_formula_two (U : Matrix.unitaryGroup (Fin 2) ℂ) (t : ℝ)
    (x : Fin 2) (ρ : Mat 2) :
    Itilde U t (other x) ρ = (1/(2:ℂ)) •
      (((((lowB t)^2:ℝ):ℂ)*Matrix.trace (ρ*(1-Q U x))) • Q U x +
        lowerA U t x * ρ * lowerA U t x) := by
  let P := Q U (other x)
  have hp : 1-Q U x = P := (Q_other U x).symm
  have hq : Q U x = 1-P := by
    simpa only [other_involution] using Q_other U (other x)
  have hh : lowH 2 t = lowA 2 t+lowB t := by unfold lowH; norm_num
  have hA : lowerA U t x = (lowA 2 t:ℂ) • (1:Mat 2) + (lowB t:ℂ) • P := by
    unfold lowerA
    rw [hh, hq]
    push_cast
    rw [add_smul, smul_sub]
    abel
  rw [hp, hq, hA]
  change (1/(2:ℂ)) • (((((b t)^2:ℝ):ℂ)*Matrix.trace (ρ*P)) • (1:Mat 2) +
      ((a2 2 t*b t:ℝ):ℂ) • (ρ*P+P*ρ) + (((a2 2 t)^2:ℝ):ℂ) • ρ) = _
  rw [upper_a_eq]
  change (1/(2:ℂ)) • (((((lowB t)^2:ℝ):ℂ)*Matrix.trace (ρ*P)) • (1:Mat 2) +
      ((lowA 2 t*lowB t:ℝ):ℂ) • (ρ*P+P*ρ) + (((lowA 2 t)^2:ℝ):ℂ) • ρ) = _
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, smul_sub, smul_add]
  have hP : P*ρ*P = Matrix.trace (ρ*P) • P := Q_sandwich U (other x) ρ
  rw [hP, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_pow]
  ring

lemma meter_two (U : Matrix.unitaryGroup (Fin 2) ℂ) (t : ℝ) (x : Fin 2) :
    Qs U (sMax 2 t) x = (lowS 2 t:ℂ) • Q U (other x) +
      (((1-lowS 2 t)/(2:ℝ):ℝ):ℂ) • (1:Mat 2) := by
  rw [Qs, upper_s_two]
  change ((-lowS 2 t:ℝ):ℂ) • Q U x + _ = _
  rw [Q_other]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

lemma unique_at_two (U : Matrix.unitaryGroup (Fin 2) ℂ) {t : ℝ}
    (htl : -1/((2:ℝ)^2-1) ≤ t) (htu : t ≤ 1)
    (J : Fin 2 → Mat 2 →ₗ[ℂ] Mat 2) (hj : joint U t J) : agrees U t J := by
  let e : Fin 2 ≃ Fin 2 := ⟨other, other, other_involution, other_involution⟩
  have hup := upper_after_relabel (by decide : 2 ≤ 2) U htl htu J hj e (meter_two U t)
  intro x ρ
  have he := hup (other x)
  change J (other (other x)) = Itilde U t (other x) at he
  rw [other_involution] at he
  rw [he]
  exact upper_formula_two U t x ρ

end LowerInstrument




open scoped BigOperators ComplexOrder MatrixOrder

namespace LowerInstrument

lemma broad_range {d : ℕ} (hd : 2 ≤ d) {t : ℝ}
    (ht : (if d=2 then -1/((d:ℝ)^2-1) else ((d:ℝ)-2)/(2*((d:ℝ)-1))) ≤ t) :
    -1/((d:ℝ)^2-1) ≤ t := by
  by_cases he : d=2
  · simpa [he] using ht
  · have hR : (2:ℝ) ≤ d := by exact_mod_cast hd
    have hden : 0 < (d:ℝ)^2-1 := by nlinarith
    have h0 : -1/((d:ℝ)^2-1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hden.le
    have h1 : 0 ≤ ((d:ℝ)-2)/(2*((d:ℝ)-1)) := div_nonneg (by linarith) (by linarith)
    simp only [ite_eq_right he] at ht
    exact h0.trans (h1.trans ht)

lemma unique_if {d : ℕ} (hd : 2 ≤ d) (U : Matrix.unitaryGroup (Fin d) ℂ) {t : ℝ}
    (htl : -1/((d:ℝ)^2-1) ≤ t) (htu : t ≤ 1) (h : d=2 ∨ t=1) :
    ∀ J, joint U t J → agrees U t J := by
  intro J hj
  rcases h with e | e
  · subst d
    exact unique_at_two U htl htu J hj
  · subst t
    exact unique_at_one hd U J hj

end LowerInstrument
