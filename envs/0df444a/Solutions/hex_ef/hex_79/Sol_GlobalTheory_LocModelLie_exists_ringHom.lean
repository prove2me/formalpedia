-- Prove2me | solution 1 for GlobalTheory.LocModelLie.exists_ringHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:26:31.369802+00:00
-- url     : https://prove2.me/submissions/9637af4a-c903-4f72-931e-97490662f63d

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_35.hex_09.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalizationModelLieAlgebraStatement
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_5d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeOfIsLocalModelAtPrime
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.LocModelLie
variable {K : Type} [Field K] [NumberField K] {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Algebra R K] [IsFractionRing R K]
namespace GlobalTheory.LocModelLie
theorem _root_.solution : ∃ f : 𝓞 K →+* R, ∀ x, algebraMap R K (f x) = algebraMap (𝓞 K) K x := by
  have h : ∀ x : 𝓞 K, algebraMap (𝓞 K) K x ∈ (algebraMap R K).range := fun x =>
    IsIntegrallyClosed.isIntegral_iff.1 (x.isIntegral_coe.tower_top (A := R))
  let e := RingEquiv.ofBijective (algebraMap R K).rangeRestrict
    ⟨fun a b hab => IsFractionRing.injective R K (congrArg Subtype.val hab), RingHom.rangeRestrict_surjective _⟩
  refine ⟨e.symm.toRingHom.comp ((algebraMap (𝓞 K) K).codRestrict _ h), fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨_, h x⟩)
end GlobalTheory.LocModelLie
