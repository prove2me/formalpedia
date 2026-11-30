-- Prove2me | Theorems.hex_00.hex_45.Thm_GlobalTheory_TorCls_AtP_inclK_one_bijective
-- name    : GlobalTheory.TorCls.AtP.inclK_one_bijective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:25:30.464043+00:00
-- url     : https://prove2.me/theorems/00456661-d441-5573-9d4a-33454b83ca69
-- title:
--   At P: incl K one bijective
-- statement:
--   The At P construction uses the incl K one bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQrOneBijective.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQrOneBijective.lean#L22-L33

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_65.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQrOneBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TorCls GlobalTheory.TorCls.AtP
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.TorCls.AtP.inclK_one_bijective (K : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Function.Bijective (inclK p K 1) := by sorry
