-- Prove2me | Theorems.hex_10.hex_6d.Thm_P2M_GlobalTheory_Dict_SumFree_smul_quot__0b5b45673747
-- name    : P2M_GlobalTheory_Dict_SumFree_smul_quot__0b5b45673747
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:42:42.673693+00:00
-- url     : https://prove2.me/theorems/106da82b-014a-48ae-96ce-622cd91adf08
-- title:
--   P2 M Global Theory Dict Sum Free smul quot  0b5b45673747: P2 M Global Theory Dict Sum Free smul quot  0b5b45673747
-- statement:
--   The P2 M Global Theory Dict Sum Free smul quot  0b5b45673747 construction uses the P2 M Global Theory Dict Sum Free smul quot  0b5b45673747 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SumMovedVacuumTranslatesEqFreeRowTestFunction.lean#L195-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SumMovedVacuumTranslatesEqFreeRowTestFunction.lean#L195-L199

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Dict
open scoped ComplexConjugate Real Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.SumFree
open GlobalTheory.SW.TensLat GlobalTheory.SW.RecSum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
variable {D : SW.Level X} {M : ℕ} {𝔐 𝔍 𝔞 : Ideal (𝓞 E)} {α : 𝓞 E} {Λ Λ' Λ'' : Lt E n}
  {L N : Lt E r} {y : Matrix (Fin n) (Fin r) E}

theorem P2M_GlobalTheory_Dict_SumFree_smul_quot__0b5b45673747 (h0 : α ≠ 0) (hα : Ideal.span {α} = 𝔍 * 𝔞) {a : 𝓞 E} (ha : a ∈ 𝔞)
    {u : Fin r → E} (hu : u ∈ 𝔍 • N) : a • (cc (α : E) / (α : E)) • u ∈ N := by sorry

alias «GlobalTheory».«Dict».«SumFree».«smul_quot'» := P2M_GlobalTheory_Dict_SumFree_smul_quot__0b5b45673747
