-- Prove2me | Theorems.hex_37.hex_b4.Thm_GlobalTheory_HL_stabilizer_res
-- name    : GlobalTheory.HL.stabilizer_res
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:53:01.943395+00:00
-- url     : https://prove2.me/theorems/37b44e3d-624b-571f-ab19-74d6c6f5dec5
-- title:
--   HL: stabilizer res
-- statement:
--   The HL construction uses the stabilizer res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MassGenusRestrictedProduct.lean#L98-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MassGenusRestrictedProduct.lean#L98-L101

import Mathlib
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_a2.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitMassEqOfFiniteDoubleCosetsStatement
import Definitions.hex_f1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeRelIndexPiUnivEqFinprod
import Definitions.hex_f8.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassGenusRestrictedProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HL
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.HL

theorem GlobalTheory.HL.stabilizer_res {P : Type} [Group P] (R : Subgroup P) {Y : Type} [MulAction P Y] (y : Y) :
    MulAction.stabilizer R y = (MulAction.stabilizer P y).subgroupOf R := by sorry
