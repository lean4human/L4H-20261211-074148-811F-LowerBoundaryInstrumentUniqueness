import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder

def wishpool_target_prop : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (t : ℝ),
      (if d = 2 then -1 / ((d : ℝ) ^ 2 - 1)
       else ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1))) ≤ t →
      t ≤ 1 →
      let b : ℝ := Real.sqrt (1 - t)
      let a : ℝ := (Real.sqrt (1 + ((d : ℝ) ^ 2 - 1) * t) - b) / (d : ℝ)
      let s : ℝ :=
        -2 * (1 - t + Real.sqrt ((1 - (d : ℝ) ^ 2) * t ^ 2 +
          ((d : ℝ) ^ 2 - 2) * t + 1)) / (d : ℝ) ^ 2
      let Q : Fin d → Matrix (Fin d) (Fin d) ℂ := fun x =>
        (U : Matrix (Fin d) (Fin d) ℂ) * Matrix.single x x (1 : ℂ) *
          (U : Matrix (Fin d) (Fin d) ℂ).conjTranspose
      let A : Fin d → Matrix (Fin d) (Fin d) ℂ := fun x =>
        ((a + 2 * b / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          (b : ℂ) • Q x
      let shift : Fin d → Fin d → Fin d := fun k z =>
        ⟨(k.val + z.val) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt z.isLt)⟩
      let omega : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))
      let W : Fin d → Fin d → Matrix (Fin d) (Fin d) ℂ := fun k l =>
        let standard : Matrix (Fin d) (Fin d) ℂ := fun row col =>
          if row = shift k col then omega ^ (l.val * col.val) else 0
        (U : Matrix (Fin d) (Fin d) ℂ) * standard *
          (U : Matrix (Fin d) (Fin d) ℂ).conjTranspose
      let joint (J : Fin d → (Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)) :
          Prop :=
        (∀ x, (show Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ from
          fun (outRow, inRow) (outCol, inCol) =>
            J x (Matrix.single inRow inCol (1 : ℂ)) outRow outCol).PosSemidef) ∧
        (∀ ρ, (∑ x : Fin d, J x ρ) =
          (t : ℂ) • ρ + ((((1 - t) / (d : ℝ) : ℝ) : ℂ) * Matrix.trace ρ) •
            (1 : Matrix (Fin d) (Fin d) ℂ)) ∧
        (∀ x ρ, Matrix.trace (J x ρ) =
          Matrix.trace (ρ * ((s : ℂ) • Q x +
            (((1 - s) / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))))
      let covariant
          (J : Fin d → (Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)) :
          Prop :=
        ∀ k l z ρ, W k l * J z ρ * (W k l).conjTranspose =
          J (shift k z) (W k l * ρ * (W k l).conjTranspose)
      let agreesWithFormula
          (J : Fin d → (Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin d) (Fin d) ℂ)) :
          Prop :=
        ∀ x ρ, J x ρ =
          (1 / (d : ℂ)) •
            (((((b ^ 2 : ℝ) : ℂ) * Matrix.trace (ρ * (1 - Q x))) • Q x) +
              A x * ρ * A x)
      (∃ J, joint J ∧ covariant J ∧ agreesWithFormula J) ∧
        ((∀ J, joint J → agreesWithFormula J) ↔ (d = 2 ∨ t = 1)) ∧
        ((∀ J, joint J → covariant J → agreesWithFormula J) ↔ (d = 2 ∨ t = 1))
