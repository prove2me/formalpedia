-- Prove2me | solution 1 for GlobalTheory.EvenTriv.surjective_cube_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:46:01.359144+00:00
-- url     : https://prove2.me/submissions/82cd2442-4d2f-41fb-b657-ddd7fdf7fb31

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsValueEq
import Definitions.hex_2b.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsUniqueNormPrim
import Definitions.hex_be.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalStructureAndSymmetricOfCubeGen
import Definitions.hex_89.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RangeSubsetAbLocusOfIsProper
import Definitions.hex_df.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTrivDeltaAndEvenUnique
import Definitions.hex_a1.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SurjectiveCubeOfGeneric
import Theorems.hex_c5.hex_d4.Thm_GlobalTheory_CubeGen_surjective_appTop
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_12.hex_2e.Thm_GlobalTheory_grpObj_geometricallyIntegral_of_smooth
import Theorems.hex_63.hex_f0.Thm_GlobalTheory_range_subset_abLocus_of_isProper
import Theorems.hex_7d.hex_76.Thm_GlobalTheory_smooth_geometricallyIntegral_abLocus_tensorObj
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.EvenTriv
open GlobalTheory.PairingLevels
namespace GlobalTheory.EvenTriv
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] (G : Over (Spec (CommRingCat.of R))) [GrpObj G]
    (hG : IsSemiAbelian G) (hp : IsProper (pullback.snd G.hom (jK R))) :
    Function.Surjective (G3 G).hom.appTop.hom := by
  have hab : genericPoints (Spec (CommRingCat.of R)) ⊆ abLocus G := by
    have : IsProper ((Over.pullback (jK R)).obj G).hom := hp
    refine Set.Subset.trans ?_ (range_subset_abLocus_of_isProper (G' := (Over.pullback (jK R)).obj G) hG
      (IsPullback.of_hasPullback G.hom (jK R)))
    rw [genericPoints_eq_singleton, genericPoint_eq_bot_of_affine]
    rintro _ rfl
    refine ⟨(⊥ : PrimeSpectrum (FractionRing R)), PrimeSpectrum.ext ?_⟩
    exact Ideal.comap_bot_of_injective _ (IsFractionRing.injective R (FractionRing R))
  have a₁ := hG.smooth
  have := hG.geomConnected
  have b₁ := GlobalTheory.grpObj_geometricallyIntegral_of_smooth _ G
  obtain ⟨a₂, b₂, c₂⟩ := GlobalTheory.smooth_geometricallyIntegral_abLocus_tensorObj _ G G a₁ a₁ b₁ b₁
  obtain ⟨a₃, b₃, c₃⟩ := GlobalTheory.smooth_geometricallyIntegral_abLocus_tensorObj _ G _ a₁ a₂ b₁ b₂
  exact CubeGen.surjective_appTop _ (lift 1 (lift 1 1)) a₃ b₃ inferInstance
    ((Set.subset_inter hab ((Set.subset_inter hab hab).trans c₂)).trans c₃)
end GlobalTheory.EvenTriv
