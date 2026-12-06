-- Prove2me | solution 1 for GlobalTheory.TorusPart.exists_isActPull_isRosati
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:56:58.686429+00:00
-- url     : https://prove2.me/submissions/91a10c3a-36e6-49b0-8cb8-c19d86aac3b8

import Mathlib
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKerTorusExtension
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RosatiAdjOfIsGrpPullback
import Theorems.hex_5d.hex_d1.Thm_GlobalTheory_TorusPart_rosatiAdj_of_isGrpPullback
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_11.hex_c1.Thm_GlobalTheory_SecTwist_lbIso_refl
import Theorems.hex_bc.hex_f4.Thm_GlobalTheory_TorusPart_exists_isActPull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_6c.hex_b3.Thm_GlobalTheory_lbIso_refl
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.NeronCurve GlobalTheory.SS GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusPart
open GlobalTheory GlobalTheory.TorusPart
namespace GlobalTheory.TorusPart
theorem _root_.solution : ∀ (O : Type) [CommRing O] (c : O →+* O) (S S' : Scheme.{0}) (f : S' ⟶ S)
    (P : Out.PolAV S) (j : OAct O P.A),
    IsRosati c P j → ∃ (P' : Out.PolAV S') (j' : OAct O P'.A) (ψ : P'.A.left ⟶ P.A.left),
      IsActPull j' j f ψ ∧ IsRosati c P' j' := by
  intro O _ c S S' f P j h
  have hp := exists_isActPull f j
  exact ⟨StrictPull.polPull P f, OAct.pullback f P.A j, pullback.fst P.A.hom f, hp, fun a =>
    rosatiAdj_of_isGrpPullback P (StrictPull.polPull P f) hp.1
      (PolBaseChange.lbIso_refl (StrictPull.polPull P f).isLB) (hp.2 a) (hp.2 (c a)) (h a)⟩
end GlobalTheory.TorusPart
