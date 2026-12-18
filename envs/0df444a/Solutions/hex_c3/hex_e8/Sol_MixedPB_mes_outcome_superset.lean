-- Prove2me | solution 1 for MixedPB.mes_outcome_superset
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:05:01.153696+00:00
-- url     : https://prove2.me/submissions/118e620b-6236-4312-a9d5-e548970de20b

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB
namespace MESSup

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem run_chosen_mono (I : Instance n P) (μ : P → ℝ) {s u : MESState n P}
    (h : MESRun I μ s u) : s.chosen ⊆ u.chosen := by
  induction h with
  | refl s => exact subset_rfl
  | step s t u p ρ _ ht _ ih =>
    subst ht
    exact (Finset.subset_insert p s.chosen).trans ih

end MESSup
end MixedPB

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (P₀ : Finset P) (b : Fin n → ℝ) (Pstar : Finset P)
    (h : IsMESOutcome I μ P₀ b Pstar) : P₀ ⊆ Pstar := by
  obtain ⟨s, hrun, -, rfl⟩ := h
  exact MixedPB.MESSup.run_chosen_mono I μ hrun
