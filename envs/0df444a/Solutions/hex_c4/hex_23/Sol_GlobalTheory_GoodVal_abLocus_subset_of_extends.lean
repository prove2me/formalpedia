-- Prove2me | solution 1 for GlobalTheory.GoodVal.abLocus_subset_of_extends
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:27:15.464951+00:00
-- url     : https://prove2.me/submissions/4d258db0-0adb-4d31-96ed-45ce8c6b5317

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_41.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GroupSchemeMorphismDescends
import Definitions.hex_e5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsMonHomIffOfIsGrpPullback
import Definitions.hex_e4.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGrpSchemeDescendsToFgSubring
import Definitions.hex_e8.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomDescendsToFgIntermediateField
import Definitions.hex_ae.hex_52.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetAbelianLocusOfGoodReduction
import Theorems.hex_96.hex_f5.Thm_GlobalTheory_ExtUnique_flat_and_isSeparated_of_isSemiAbelian
import Theorems.hex_4c.hex_49.Thm_GlobalTheory_ExtUnique_isIso_of_pullback
import Theorems.hex_d9.hex_c1.Thm_GlobalTheory_ExtUnique_spec_fractionRing
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_51.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocusOne
import Theorems.hex_ca.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocus_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.GoodVal
namespace GlobalTheory.GoodVal
theorem _root_.solution {T L : Type} [CommRing T] [Field L] [Algebra T L] [IsFractionRing T L]
    {B H : Over (Sp T)} [GrpObj B] [GrpObj H] (hB : IsSemiAbelian B) (hH : IsSemiAbelian H)
    (E : (Over.pullback (spMap (algebraMap T L))).obj B ≅ (Over.pullback (spMap (algebraMap T L))).obj H)
    (Φ : B ⟶ H) (Ψ : H ⟶ B) (hΦ : (Over.pullback (spMap (algebraMap T L))).map Φ = E.hom)
    (hΨ : (Over.pullback (spMap (algebraMap T L))).map Ψ = E.inv) : abLocus B ⊆ abLocus H := by
  obtain ⟨_, _⟩ := ExtUnique.flat_and_isSeparated_of_isSemiAbelian B hB
  obtain ⟨_, _⟩ := ExtUnique.flat_and_isSeparated_of_isSemiAbelian H hH
  obtain ⟨_, _⟩ := ExtUnique.spec_fractionRing T L
  have : IsIso Φ := ExtUnique.isIso_of_pullback (spMap (algebraMap T L)) E Φ Ψ hΦ hΨ
  have : IsIso Φ.left := inferInstanceAs (IsIso ((Over.forget _).map Φ))
  have hsq : IsPullback Φ.left B.hom H.hom (𝟙 _) := IsPullback.of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
  exact fun x hx => (abLocus_pullback abLocusOne hH hsq x).2 hx
end GlobalTheory.GoodVal
