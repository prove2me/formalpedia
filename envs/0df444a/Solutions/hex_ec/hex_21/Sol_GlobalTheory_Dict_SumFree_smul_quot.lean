-- Prove2me | solution 1 for GlobalTheory.Dict.SumFree.smul_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:39:09.98782+00:00
-- url     : https://prove2.me/submissions/ccf92a54-8aef-4e5b-b04f-f052f9789c32

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_6b.hex_52.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ProjProjOfGood
import Definitions.hex_52.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunction
import Theorems.hex_50.hex_a3.Thm_GlobalTheory_SW_Lev_coe_bar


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
namespace GlobalTheory.Dict.SumFree
theorem _root_.solution (h0 : α ≠ 0) (hα : Ideal.span {α} = 𝔍 * 𝔞) {a j : 𝓞 E} (ha : a ∈ 𝔞)
    (hj : j ∈ 𝔍) {u : Fin r → E} (hu : u ∈ N) :
    a • (cc (α : E) / (α : E)) • j • u ∈ N := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (hα ▸ Ideal.mul_mem_mul hj ha)
  have h1 : (α : E) ≠ 0 := by exact_mod_cast h0
  have h2 : (c : E) * α = j * a := by exact_mod_cast congrArg (fun x : 𝓞 E => (x : E)) hc
  have : a • (cc (α : E) / (α : E)) • j • u = (c * Lev.bar α) • u := by
    funext i
    change (a : E) * (cc (α : E) / α * ((j : E) * u i)) = ((c * Lev.bar α : 𝓞 E) : E) * u i
    rw [show ((c * Lev.bar α : 𝓞 E) : E) = c * cc (α : E) from by rw [← Lev.coe_bar]; rfl]
    field_simp
    linear_combination (-(cc (α : E)) * u i) * h2
  rw [this]
  exact N.smul_mem _ hu
end GlobalTheory.Dict.SumFree
