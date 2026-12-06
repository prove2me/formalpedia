-- Prove2me | solution 1 for GlobalTheory.PullbackFinitePoint.residueDegree_ne_zero_of_fieldPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:17:36.817341+00:00
-- url     : https://prove2.me/submissions/3d47d8f9-af20-4174-a312-399f79b8ccec

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_10.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPointResidueNonzero
import Theorems.hex_c3.hex_b7.Thm_GlobalTheory_PullbackFinitePoint_residueDegree_ne_zero_of_surjectiveOnStalks
import Theorems.hex_34.hex_b8.Thm_GlobalTheory_PullbackFinitePoint_residueDegree_SpecMap_ne_zero
import Theorems.hex_43.hex_58.Thm_GlobalTheory_CurveDegreesCompare_residueDegree_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.PullbackFinitePoint
namespace GlobalTheory.PullbackFinitePoint
theorem _root_.solution {P Y : Scheme.{0}} {L : Type} [Field L]
    (w : Spec (CommRingCat.of L) ⟶ P) (π : P ⟶ Y) (y : Y)
    (φ : Y.residueField y ⟶ CommRingCat.of L) (hφ : φ.hom.Finite)
    (h : w ≫ π = Spec.map φ ≫ Y.fromSpecResidueField y) (q : Spec (CommRingCat.of L)) :
    π.residueDegree (w q) ≠ 0 := by
  have h₁ := CurveDegreesCompare.residueDegree_comp w π q
  rw [h, CurveDegreesCompare.residueDegree_comp] at h₁
  have h₂ := mul_ne_zero (residueDegree_ne_zero_of_surjectiveOnStalks
    (Y.fromSpecResidueField y) (Spec.map φ q)) (residueDegree_SpecMap_ne_zero φ hφ q)
  rw [h₁] at h₂
  exact left_ne_zero_of_mul h₂
end GlobalTheory.PullbackFinitePoint
