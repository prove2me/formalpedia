-- Prove2me | solution 1 for PositivityTheory.KB.StokesSlices.Hyp.invC_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:19:50.412375+00:00
-- url     : https://prove2.me/submissions/797bedef-e657-4366-918b-7304d65c40a9

import Definitions.hex_c7.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SubSlice
import Definitions.hex_7a.hex_cf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_InsertNthSuccEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Function MeasureTheory
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices
open PositivityTheory.KB.StokesSlices.Hyp
variable {n : ℕ}
namespace PositivityTheory.KB.StokesSlices.Hyp
theorem _root_.solution (i : Fin (n + 1)) {s : Fin (n + 1) → ℝ} (hs : s ∈ Δ (n + 1)) : invC i s ∈ Δ (n + 1) := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases h : j = i
    · subst h; simp [invC]; linarith [hs.2]
    · simp [invC, update_of_ne h, hs.1 j]
  · rw [sum_invC]; linarith [hs.1 i]
end PositivityTheory.KB.StokesSlices.Hyp
