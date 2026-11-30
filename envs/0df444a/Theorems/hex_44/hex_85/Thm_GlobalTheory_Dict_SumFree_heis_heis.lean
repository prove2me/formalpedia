-- Prove2me | Theorems.hex_44.hex_85.Thm_GlobalTheory_Dict_SumFree_heis_heis
-- name    : GlobalTheory.Dict.SumFree.heis_heis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:37:51.429518+00:00
-- url     : https://prove2.me/theorems/4485b5b4-c47d-59f8-bfd7-e5f1dcbdddf1
-- title:
--   Sum Free: heis heis
-- statement:
--   The Sum Free construction uses the heis heis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SumMovedVacuumTranslatesEqFreeRowTestFunction.lean#L473-L487
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/SumMovedVacuumTranslatesEqFreeRowTestFunction.lean#L473-L487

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
variable {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas)
  (he : Even n)
include idx hs he

theorem GlobalTheory.Dict.SumFree.heis_heis {M : ℕ} {Λ : Lt E n} (hΛ : Λ ∈ Vset E n M) {L : Lt E r} (hL : SelfD X L)
    {𝔠 : Ideal (𝓞 E)} {y δ : Matrix (Fin n) (Fin r) E}
    (hy : y ∈ tens Λ ((Ideal.span {2} * 𝔠) • L)) (hδ : δ ∈ tens Λ ((Ideal.span {2} * 𝔠) • L))
    {v : TF n g} (hv : IsSB v) : heisG X bas y (heisG X bas δ v) = heisG X bas (y + δ) v := by sorry
