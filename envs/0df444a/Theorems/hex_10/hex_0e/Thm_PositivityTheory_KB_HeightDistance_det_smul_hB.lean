-- Prove2me | Theorems.hex_10.hex_0e.Thm_PositivityTheory_KB_HeightDistance_det_smul_hB
-- name    : PositivityTheory.KB.HeightDistance.det_smul_hB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T16:11:44.380617+00:00
-- url     : https://prove2.me/theorems/100e5de7-5e7b-5359-8fbe-3fcfbac4d77c
-- title:
--   Height Distance: det smul h B
-- statement:
--   The Height Distance construction uses the det smul h B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeightContinuity/ContinuousHt.lean#L145-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeightContinuity/ContinuousHt.lean#L145-L153

import Definitions.hex_f0.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
import Definitions.hex_c3.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_ContinuousHt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V.KT
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}

theorem PositivityTheory.KB.HeightDistance.det_smul_hB (t : ℝ) (B : InfinitePlace L → Matrix (Fin N) (Fin N) ℂ) (w : InfinitePlace L) :
    (mat (t • hB B) w).det.re = t ^ N * ‖(B w).det‖ ^ 2 := by sorry
