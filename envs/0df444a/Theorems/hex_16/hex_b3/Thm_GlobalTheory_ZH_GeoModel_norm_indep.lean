-- Prove2me | Theorems.hex_16.hex_b3.Thm_GlobalTheory_ZH_GeoModel_norm_indep
-- name    : GlobalTheory.ZH.GeoModel.norm_indep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:25:38.966659+00:00
-- url     : https://prove2.me/theorems/16b3a905-5744-5adc-9aac-a488fa186c65
-- title:
--   Geo Model: norm indep
-- statement:
--   The Geo Model construction uses the norm indep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/ExistsLevelPoint.lean#L138-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Degenerations/ExistsLevelPoint.lean#L138-L182

import Mathlib
import Definitions.hex_6a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsBasisB
import Definitions.hex_2b.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsLevelPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GeoModel
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.UT
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {ρ : S.Real} {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p}

theorem GlobalTheory.ZH.GeoModel.norm_indep {X : Scheme.{0}} (L : LB X) {K : Type} [Fintype K] (ψ : K → (Sp (OO p) ⟶ X)) (ε : K → ℤ)
    (t : LB.Gen (LB.LinComb L (fun k => gPt p ≫ ψ k) ε)) (ht : t.IsGen) (j j' : K → L.ι)
    (hj : ∀ k, ⊤ ≤ ψ k ⁻¹ᵁ L.U (j k)) (hj' : ∀ k, ⊤ ≤ ψ k ⁻¹ᵁ L.U (j' k)) :
    ‖valF (𝟙 (Sp (PadicAlgCl p))) _ (t.s j).val‖ = ‖valF (𝟙 (Sp (PadicAlgCl p))) _ (t.s j').val‖ ∧
      valF (𝟙 (Sp (PadicAlgCl p))) _ (t.s j).val ≠ 0 := by sorry
