-- Prove2me | solution 1 for GlobalTheory.BaseModelEx.natCast_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:05:55.691391+00:00
-- url     : https://prove2.me/submissions/abf2fdff-863a-4bee-afd0-7cd91cad7ebb

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_25.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GoodPullback
import Definitions.hex_79.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientSubringDedekindCompatibleEmbed
import Definitions.hex_27.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsDominantPullbackFstOfFlatOfInjective
import Definitions.hex_a2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsActionModelOfExt
import Definitions.hex_4d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoprimeLevelStatement
import Definitions.hex_ea.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelChangeExtendsBaseModelStatement
import Definitions.hex_80.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleSurjectiveLevelMapStatement
import Definitions.hex_84.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliLevelQuotientByFiniteGroupStatement
import Definitions.hex_45.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushforwardPolarisationBundleInvertibleOnModelStatement
import Definitions.hex_ac.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsQuotientModelByTameFiniteGroupStatement
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientInclusionsEtaleOpenImmersionStatement
import Definitions.hex_83.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IterateEqIdOfTrivialOnFixedFibreStatement
import Definitions.hex_e3.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteOrderAutomorphismFixingLevelTrivialOnFixedStatement
import Definitions.hex_ca.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsCompactModelAboveFullLevelStatement
import Definitions.hex_df.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsBaseModelSemiAbelian
import Theorems.hex_87.hex_5c.Thm_GlobalTheory_BaseModelEx_natCast_ne_zero_of_pt
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
noncomputable section
open GlobalTheory GlobalTheory.BaseModelEx
namespace GlobalTheory.BaseModelEx
theorem _root_.solution {X : Scheme.{0}} {R R' : Type} [CommRing R] [CommRing R'] (f : X ⟶ Sp R) (g : X ⟶ Sp R')
    {S : ℕ} (h : IsUnit (S : R')) (x : X) : (S : R) ∉ (f x).asIdeal := by
  have h1 : (S : X.residueField x) ≠ 0 := natCast_ne_zero_of_pt (X.fromSpecResidueField x ≫ g) h
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (X.fromSpecResidueField x ≫ f)
  have h2 : f x = (Spec.map φ) (IsLocalRing.closedPoint _) := by
    rw [hφ]
    exact (congrArg f (Scheme.fromSpecResidueField_apply x (IsLocalRing.closedPoint _))).symm
  rw [h2]
  intro hS
  have h3 : φ.hom (S : R) ∈ IsLocalRing.maximalIdeal (X.residueField x) := hS
  rw [map_natCast, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero] at h3
  exact h3 h1
end GlobalTheory.BaseModelEx
