-- Prove2me | Theorems.hex_39.hex_0a.Thm_GlobalTheory_Dict_SumFree_smul_tens_left
-- name    : GlobalTheory.Dict.SumFree.smul_tens_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:32:33.966174+00:00
-- url     : https://prove2.me/theorems/390a29e2-5b8d-5634-8d94-ab1a20e3abfd
-- title:
--   Sum Free: smul tens left
-- statement:
--   The Sum Free construction uses the smul tens left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SumMovedVacuumTranslatesEqFreeRowTestFunction.lean#L42-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SumMovedVacuumTranslatesEqFreeRowTestFunction.lean#L42-L48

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
variable {M : ℕ} {Λ Λ₁ Λ₂ : Lt E n} {𝔪 𝔞 𝔟 : Ideal (𝓞 E)} {N : Lt E r}
  {y : Matrix (Fin n) (Fin r) E}
omit [IsCMField E]

theorem GlobalTheory.Dict.SumFree.smul_tens_left {b : E} (h : ∀ v ∈ Λ₁, b • v ∈ Λ₂) (hy : y ∈ tens Λ₁ N) :
    b • y ∈ tens Λ₂ N := by sorry
