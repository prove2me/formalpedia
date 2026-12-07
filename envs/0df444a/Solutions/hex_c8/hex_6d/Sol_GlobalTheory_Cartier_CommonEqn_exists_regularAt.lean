-- Prove2me | solution 1 for GlobalTheory.Cartier.CommonEqn.exists_regularAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:48:20.169482+00:00
-- url     : https://prove2.me/submissions/b6a6dfab-1252-4255-8095-c7a0d5599ebf

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CartierLocalEquationCommon
import Theorems.hex_1f.hex_69.Thm_GlobalTheory_Cartier_CommonEqn_exists_pow_mul_eq
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_16.hex_a5.Thm_GlobalTheory_Adelic_projSys_gen_mem
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_1b.hex_f6.Thm_GlobalTheory_Cartier_unitAt_fnOf_iff
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_d7.hex_3f.Thm_GlobalTheory_ProjVar_Var_HasVal_mul
import Theorems.hex_2e.hex_28.Thm_GlobalTheory_ProjVar_Var_HasVal_pow
import Theorems.hex_06.hex_3f.Thm_GlobalTheory_ProjVar_Var_RegC_exists_nhds
import Theorems.hex_36.hex_c5.Thm_GlobalTheory_ProjVar_Var_SecReg_mul
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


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
theorem _root_.solution [IsAffine X] {D : CartierDiv X} {x : X} {g : X.functionFieldˣ}
    (hg : D.IsEqn x g) (y : X) : ∃ s : Γ(X, ⊤), x ∈ X.basicOpen s ∧
      D.RegularAt y (fnOf ⊤ trivial s * (g : X.functionField)⁻¹) := by
  obtain ⟨U, hU, hgU⟩ := hg.exists_nhds
  obtain ⟨V, hV, g', hgV⟩ := D.exists_isEqn_nhds y
  obtain ⟨t, htU, ht⟩ := (isAffineOpen_top X).exists_basicOpen_le ⟨x, hU⟩ trivial
  obtain ⟨t', htV, ht'⟩ := (isAffineOpen_top X).exists_basicOpen_le ⟨y, hV⟩ trivial
  have hgen : genericPoint X ∈ X.basicOpen (t * t') := by
    rw [X.basicOpen_mul]; exact ⟨gen_mem ht, gen_mem ht'⟩
  obtain ⟨n, a, e⟩ := exists_pow_mul_eq (t * t') hgen
    (f := (g' : X.functionField) / g) fun z hz => by
      rw [X.basicOpen_mul] at hz
      exact ((hgU z (htU hz.1)).iff_unitAt.1 (hgV z (htV hz.2))).regAt
  have hu : UnitAt y (fnOf ⊤ trivial (t' ^ n)) := by
    refine (unitAt_fnOf_iff (U := ⊤) trivial _ _).2 ?_
    rw [X.mem_basicOpen_top, map_pow]
    exact ((X.mem_basicOpen_top _ _).1 ht').pow n
  refine ⟨t ^ n, ?_, g', hgV y hV, ?_⟩
  · rw [X.mem_basicOpen_top, map_pow]
    exact ((X.mem_basicOpen_top _ _).1 ht).pow n
  · have := (regAt_fnOf (U := ⊤) (x := y) trivial trivial a).mul hu.inv.regAt
    rw [← e] at this
    convert this using 1
    have h0 := hu.ne_zero
    rw [map_pow] at h0
    rw [map_mul, map_pow, map_pow, mul_pow]
    field_simp
end GlobalTheory.Cartier.CommonEqn
