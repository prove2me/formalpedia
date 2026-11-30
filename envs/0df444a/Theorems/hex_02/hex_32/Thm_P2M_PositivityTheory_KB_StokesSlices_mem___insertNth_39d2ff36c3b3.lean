-- Prove2me | Theorems.hex_02.hex_32.Thm_P2M_PositivityTheory_KB_StokesSlices_mem___insertNth_39d2ff36c3b3
-- name    : P2M_PositivityTheory_KB_StokesSlices_mem___insertNth_39d2ff36c3b3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:55:42.021944+00:00
-- url     : https://prove2.me/theorems/0232b623-0260-527f-824b-3e35ce1a683f
-- title:
--   P2 M Positivity Theory KB Stokes Slices mem   insert Nth 39d2ff36c3b3: P2 M Positivity Theory KB Stokes Slices mem   insert Nth 39d2ff36c3b3
-- statement:
--   The P2 M Positivity Theory KB Stokes Slices mem   insert Nth 39d2ff36c3b3 construction uses the P2 M Positivity Theory KB Stokes Slices mem   insert Nth 39d2ff36c3b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/SumInsertNth.lean#L14-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/StokesSimplices/SumInsertNth.lean#L14-L24

import Definitions.hex_c7.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SubSlice
import Definitions.hex_e8.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_StokesSimplices_SumInsertNth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StokesSlices

theorem P2M_PositivityTheory_KB_StokesSlices_mem___insertNth_39d2ff36c3b3 {m : ℕ} (i : Fin (m + 1)) (x : ℝ) (s : Fin m → ℝ) :
    i.insertNth x s ∈ Δ (m + 1) ↔ s ∈ Δ m ∧ x ∈ Icc 0 (1 - ∑ j, s j) := by sorry

alias «PositivityTheory».«KB».«StokesSlices».«mem_Δ_insertNth» := P2M_PositivityTheory_KB_StokesSlices_mem___insertNth_39d2ff36c3b3
