-- Prove2me | solution 1 for GlobalTheory.CM.ExSt.existsUnique_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:36.873419+00:00
-- url     : https://prove2.me/submissions/a8389a9d-decc-47ee-bd1f-164f1be34abe

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_60.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IsEmptyCmLatZero
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM
open GlobalTheory.CM.ExSt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CM.ExSt
theorem _root_.solution {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) {B : SAB H (Sp (𝓞 K))}
    {t₀ : SAB H (Sp K)} (m' : SABMap t₀ B (spMap (algebraMap (𝓞 K) K)))
    (w : Over.mk (spMap (σ.comp (algebraMap (𝓞 K) K))) ⟶ B.G) :
    ∃! x : Sp ℂ ⟶ t₀.G.left, x ≫ t₀.G.hom = spMap σ ∧ x ≫ m'.φ = w.left := by
  have hw : w.left ≫ B.G.hom = spMap σ ≫ spMap (algebraMap (𝓞 K) K) := by
    rw [Over.w w]
    show Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp]; rfl
  refine ⟨m'.cart.1.lift _ _ hw, ⟨m'.cart.1.lift_snd _ _ _, m'.cart.1.lift_fst _ _ _⟩, fun x hx => ?_⟩
  apply m'.cart.1.hom_ext
  · rw [m'.cart.1.lift_fst]; exact hx.2
  · rw [m'.cart.1.lift_snd]; exact hx.1
end GlobalTheory.CM.ExSt
