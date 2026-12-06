-- Prove2me | Theorems.hex_02.hex_78.Thm_GlobalTheory_SelfDualIndex_idx_eq
-- name    : GlobalTheory.SelfDualIndex.idx_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:51:16.774831+00:00
-- url     : https://prove2.me/theorems/027854f4-d5fa-5a17-93b2-d7d342902706
-- title:
--   Self Dual Index: idx eq
-- statement:
--   The Self Dual Index construction uses the idx eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndexIdealMulConjEqGramDetSelfDual.lean#L45-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndexIdealMulConjEqGramDetSelfDual.lean#L45-L120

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

theorem GlobalTheory.SelfDualIndex.idx_eq (Λ : Submodule (𝓞 E) (Fin p → E)) (J : Ideal (𝓞 E)) (hJ : J • GlobalTheory.BetaEx.detSpan Λ = 1) :
    GlobalTheory.FlatCM.idx E p Λ (Submodule.span (𝓞 E) (Set.range fun a => (Pi.single a (1 : E) : Fin p → E))) = J := by sorry
