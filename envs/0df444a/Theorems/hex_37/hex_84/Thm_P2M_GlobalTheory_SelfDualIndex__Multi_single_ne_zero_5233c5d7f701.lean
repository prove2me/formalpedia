-- Prove2me | Theorems.hex_37.hex_84.Thm_P2M_GlobalTheory_SelfDualIndex__Multi_single_ne_zero_5233c5d7f701
-- name    : P2M_GlobalTheory_SelfDualIndex__Multi_single_ne_zero_5233c5d7f701
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:38.48299+00:00
-- url     : https://prove2.me/theorems/3784c068-90ca-51e1-956d-6457e2e5b0eb
-- title:
--   P2 M Global Theory Self Dual Index  Multi single ne zero 5233c5d7f701: P2 M Global Theory Self Dual Index  Multi single ne zero 5233c5d7f701
-- statement:
--   The P2 M Global Theory Self Dual Index  Multi single ne zero 5233c5d7f701 construction uses the P2 M Global Theory Self Dual Index  Multi single ne zero 5233c5d7f701 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndexIdealMulConjEqGramDetSelfDual.lean#L32-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndexIdealMulConjEqGramDetSelfDual.lean#L32-L41

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_42.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGramOneZero
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_e4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetIdealSelfDualLatticeAndInterStandard
import Definitions.hex_bb.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndexIdealMulConjEqGramDetSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField
open GlobalTheory GlobalTheory.SelfDualIndex
variable {E : Type} [Field E] [NumberField E] {p : ℕ}
omit [NumberField E]

theorem P2M_GlobalTheory_SelfDualIndex__Multi_single_ne_zero_5233c5d7f701 :
    exteriorPower.ιMulti E p (fun j : Fin p => (Pi.single j (1 : E) : Fin p → E)) ≠ 0 := by sorry

alias «GlobalTheory».«SelfDualIndex».«ιMulti_single_ne_zero» := P2M_GlobalTheory_SelfDualIndex__Multi_single_ne_zero_5233c5d7f701
