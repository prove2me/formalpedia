-- Prove2me | solution 1 for GlobalTheory.CurveClosure.dim_eq_of_genFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:53:46.721296+00:00
-- url     : https://prove2.me/submissions/f90a6324-b021-4c60-9691-f5fc5d5ba69d

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_ee.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimEqSucc
import Definitions.hex_e4.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompleteCurveArithModelClosure
import Theorems.hex_e0.hex_7f.Thm_GlobalTheory_CurveClosure_le_dim_of_genFibre
import Theorems.hex_bc.hex_40.Thm_GlobalTheory_CurveClosure_dim_le_of_genFibre
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo
open GlobalTheory.LB (toMod)
open GlobalTheory.VB (degOfRank)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurveClosure
open TensorProduct
namespace GlobalTheory.CurveClosure
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (W G : Scheme.{0}) [IsIntegral W] (q : W ⟶ Sp (𝓞 F)) (g : G ⟶ W) (s : G ⟶ Sp F) (d : ℕ), IsProjOver q → CharZero Γ(W, ⊤) → IsPullback g s q (spMap (algebraMap (𝓞 F) F)) → topologicalKrullDim G = d → topologicalKrullDim W = (d + 1 : ℕ) :=
  fun F _ _ W G _ q g s d h₁ h₂ h₃ h₄ =>
    le_antisymm (dim_le_of_genFibre F W G q g s d h₁ h₂ h₃ h₄) (le_dim_of_genFibre F W G q g s d h₁ h₂ h₃ h₄)
end GlobalTheory.CurveClosure
