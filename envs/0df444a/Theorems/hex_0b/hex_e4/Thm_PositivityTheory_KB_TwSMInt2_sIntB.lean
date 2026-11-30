-- Prove2me | Theorems.hex_0b.hex_e4.Thm_PositivityTheory_KB_TwSMInt2_sIntB
-- name    : PositivityTheory.KB.TwSMInt2.sIntB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:21:04.661713+00:00
-- url     : https://prove2.me/theorems/0be49f4b-0a3b-49d3-821c-5d08375b8aa3
-- title:
--   Tw SMInt2: s Int B
-- statement:
--   The Tw SMInt2 construction uses the s Int B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/IntegralMomentReduction/SIntB.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/IntegralMomentReduction/SIntB.lean#L11-L14

import Definitions.hex_83.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_MomentEntryBounds_InstLCSL
import Definitions.hex_5e.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IntegralMomentReduction_SetLIntegralLeOfMul
import Definitions.hex_be.hex_ce.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IntegralMomentReduction_MtInvUpper
import Definitions.hex_68.hex_e2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_IntegralMomentReduction_SIntB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.TwSMInt2

theorem PositivityTheory.KB.TwSMInt2.sIntB : PositivityTheory.KB.SIntB := by sorry
