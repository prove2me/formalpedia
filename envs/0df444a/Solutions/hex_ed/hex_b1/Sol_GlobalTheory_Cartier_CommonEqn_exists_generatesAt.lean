-- Prove2me | solution 1 for GlobalTheory.Cartier.CommonEqn.exists_generatesAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:59:53.591399+00:00
-- url     : https://prove2.me/submissions/fab26805-cb76-41b1-a55d-cae5283405ac

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CartierLocalEquationCommon
import Theorems.hex_df.hex_90.Thm_GlobalTheory_Cartier_CommonEqn_generatesAt_add
import Theorems.hex_09.hex_76.Thm_GlobalTheory_Cartier_CommonEqn_exists_generatesAt_vanishesAt
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_ProjVar_Var_HasVal_add
import Theorems.hex_97.hex_31.Thm_GlobalTheory_ProjVar_Var_nef_add
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add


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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Cartier.CommonEqn
variable {X : Scheme.{0}} [IsIntegral X]
namespace GlobalTheory.Cartier.CommonEqn
theorem _root_.solution [IsAffine X] (D : CartierDiv X) (T : Finset X)
    (hT : ∀ y ∈ T, IsClosed ({y} : Set X)) : ∃ f, ∀ x ∈ T, D.GeneratesAt x f := by
  classical
  choose F hF hF' using fun x => exists_generatesAt_vanishesAt D x T hT
  refine ⟨∑ x ∈ T, F x, fun x hx => ?_⟩
  rw [← Finset.add_sum_erase T F hx]
  refine generatesAt_add (hF x) (Finset.sum_induction _ (D.VanishesAt x) (fun _ _ h h' => h.add h')
    (D.vanishesAt_zero x) fun y hy => hF' y x hx (Finset.ne_of_mem_erase hy).symm)
end GlobalTheory.Cartier.CommonEqn
