-- Prove2me | Theorems.hex_31.hex_10.Thm_GlobalTheory_T_length_quotient_smul_sup_le_intermediate
-- name    : GlobalTheory.T.length_quotient_smul_sup_le_intermediate
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:02:06.600776+00:00
-- url     : https://prove2.me/theorems/3110a4e3-d311-43a5-88a8-2cffca13bfc5
-- title:
--   T: length quotient smul sup le intermediate
-- statement:
--   The T construction uses the length quotient smul sup le intermediate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LengthQuotientSmulSupLeIntermediateStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LengthQuotientSmulSupLeIntermediateStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f7.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientSmulSupLeIntermediate
import Mathlib
import Definitions.hex_29.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientSmulSupLeIntermediateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Pointwise
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.length_quotient_smul_sup_le_intermediate : ∀ (O A : Type) [CommRing O] [AddCommGroup A] [Module O A] (Z B B' : Submodule O A) (a : O), B ≤ B' → Module.length O (↥Z ⧸ (Z.map (a • (LinearMap.id : A →ₗ[O] A)) ⊔ B).comap Z.subtype) ≤ Module.length O ((↥Z ⧸ B'.comap Z.subtype) ⧸ LinearMap.range (a • (LinearMap.id : (↥Z ⧸ B'.comap Z.subtype) →ₗ[O] (↥Z ⧸ B'.comap Z.subtype)))) + Module.length O (↥(Z ⊓ B') ⧸ B.comap (Z ⊓ B').subtype) := by sorry
