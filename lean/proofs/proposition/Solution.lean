-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import LowerInstrumentProof

open LowerInstrument

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd U t htl htu
  dsimp only
  change (∃ J, joint U t J ∧ covariant U J ∧ agrees U t J) ∧
    ((∀ J, joint U t J → agrees U t J) ↔ (d=2 ∨ t=1)) ∧
    ((∀ J, joint U t J → covariant U J → agrees U t J) ↔ (d=2 ∨ t=1))
  have ht := broad_range hd htl
  refine ⟨displayed_exists hd U ht htu, ⟨?_, unique_if hd U ht htu⟩,
    ⟨unique_only_if hd U ht htu, ?_⟩⟩
  · intro h
    exact unique_only_if hd U ht htu (fun J hj _ => h J hj)
  · intro h J hj _
    exact unique_if hd U ht htu h J hj
