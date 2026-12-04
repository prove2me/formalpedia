-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.derivOp_integrated_convDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:15:20.592749+00:00
-- url     : https://prove2.me/submissions/65dab99c-32f1-480e-b473-d120d379e5e7

import Mathlib
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
import Theorems.hex_78.hex_a6.Thm_GroundTheory_Automorphic_BanachRep_continuous_orbit
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_6a.hex_a8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_continuous_of_isSmoothFun
import Theorems.hex_b9.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_continuous_rightDeriv_comp_inv
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_6d.hex_56.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_exists_bound_rightDeriv_comp_inv
import Theorems.hex_53.hex_53.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_expG_add_smul
import Theorems.hex_6a.hex_4e.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_integrable_smul_orbit
import Theorems.hex_94.hex_f7.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isSmoothFun_comp_inv
import Theorems.hex_f9.hex_a0.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isSmoothVector_integrated
import Theorems.hex_e6.hex_d9.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_lieEquiv_apply
import Theorems.hex_58.hex_71.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_rightDeriv_comp_inv_eq_zero
import Theorems.hex_2a.hex_17.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_smul
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_d1.hex_49.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_smul
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_00.hex_bd.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_smul
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_a4.hex_79.Thm_GroundTheory_Automorphic_secondCountableTopology_subgroup_units
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.lieEquiv_apply
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Manifold
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (π : BanachRep G E)
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution {γ : G → ℂ} (hγ : h.IsTestFunction γ) (w : E) (X : 𝔤) :
    h.derivOp π X (π.integrated μ γ w) = π.integrated μ (h.convDeriv X γ) w := by
  have := secondCountableTopology_subgroup_units G
  have hec : Continuous fun t : ℝ => h.expG (t • X) :=
    h.continuous_expG.comp (continuous_id.smul continuous_const)
  have hw : Continuous fun y : G => π y w := π.continuous_orbit w
  have hκ'c : Continuous fun z : G => γ z⁻¹ := continuous_of_isSmoothFun (isSmoothFun_comp_inv hγ.1)
  have hDc := continuous_rightDeriv_comp_inv hγ.1 X

  have hshift : ∀ t : ℝ, π (h.expG (t • X)) (π.integrated μ γ w) =
      ∫ y, γ (y⁻¹ * h.expG (t • X))⁻¹ • π y w ∂μ := by
    intro t
    rw [BanachRep.integrated,
      ← (π (h.expG (t • X))).integral_comp_comm (h.integrable_smul_orbit π μ hγ w)]
    have := integral_mul_left_eq_self (μ := μ)
      (fun y => γ (y⁻¹ * h.expG (t • X))⁻¹ • π y w) (h.expG (t • X))
    rw [← this]
    congr 1
    funext y
    simp only [map_smul, ← BanachRep.map_mul_apply, mul_inv_rev, mul_assoc, inv_mul_cancel_left,
      inv_inv]
  have hderiv : ∀ (y : G) (t : ℝ), HasDerivAt (fun s : ℝ => γ (y⁻¹ * h.expG (s • X))⁻¹)
      (h.rightDeriv X (fun w : G => γ w⁻¹) (y⁻¹ * h.expG (t • X))) t := by
    intro y t
    have h1 := h.hasDerivAt_rightDeriv (isSmoothFun_comp_inv hγ.1) X (y⁻¹ * h.expG (t • X))
    have h1' : HasDerivAt (fun s : ℝ => γ (y⁻¹ * h.expG (t • X) * h.expG (s • X))⁻¹)
        (h.rightDeriv X (fun w : G => γ w⁻¹) (y⁻¹ * h.expG (t • X))) (t - t) := by
      rw [sub_self]; exact h1
    refine (h1'.comp_sub_const t t).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [mul_assoc, ← h.expG_add_smul, add_sub_cancel]
  set S : Set G := (fun p : ℝ × G => h.expG (p.1 • X) * p.2) ''
    (Metric.closedBall (0 : ℝ) 1 ×ˢ tsupport γ) with hSdef
  have hS : IsCompact S :=
    ((isCompact_closedBall 0 1).prod hγ.2).image
      ((hec.comp continuous_fst).mul continuous_snd)
  have hvanish : ∀ (y : G) (t : ℝ), t ∈ Metric.closedBall (0 : ℝ) 1 → y ∉ S →
      h.rightDeriv X (fun w : G => γ w⁻¹) (y⁻¹ * h.expG (t • X)) = 0 := by
    intro y t ht hy
    refine rightDeriv_comp_inv_eq_zero (fun hk => hy ⟨(t, (h.expG (t • X))⁻¹ * y), ⟨ht, ?_⟩, ?_⟩) X
    · simpa [mul_inv_rev] using hk
    · simp
  obtain ⟨M, hM⟩ := exists_bound_rightDeriv_comp_inv hγ.1 hγ.2 X
  have hbound : Integrable (S.indicator fun y => M * ‖π y w‖) μ := by
    refine IntegrableOn.integrable_indicator ?_ hS.measurableSet
    exact (continuous_const.mul hw.norm).continuousOn.integrableOn_compact hS
  have hint0 : Integrable (fun y => γ (y⁻¹ * h.expG ((0 : ℝ) • X))⁻¹ • π y w) μ := by
    have : (fun y => γ (y⁻¹ * h.expG ((0 : ℝ) • X))⁻¹ • π y w) = fun y => γ y • π y w := by
      funext y; simp
    rw [this]
    exact h.integrable_smul_orbit π μ hγ w
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun (t : ℝ) (y : G) => γ (y⁻¹ * h.expG (t • X))⁻¹ • π y w)
    (F' := fun (t : ℝ) (y : G) =>
      h.rightDeriv X (fun w : G => γ w⁻¹) (y⁻¹ * h.expG (t • X)) • π y w)
    (x₀ := (0 : ℝ)) (s := Metric.ball (0 : ℝ) 1)
    (bound := S.indicator fun y => M * ‖π y w‖)
    (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun t =>
      ((hκ'c.comp (continuous_inv.mul continuous_const)).smul hw).aestronglyMeasurable) hint0
    ((hDc.comp (continuous_inv.mul continuous_const)).smul hw).aestronglyMeasurable
    (Eventually.of_forall fun y t ht => by
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy, norm_smul]
        exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
      · rw [indicator_of_notMem hy, hvanish y t (Metric.ball_subset_closedBall ht) hy, zero_smul,
          norm_zero])
    hbound
    (Eventually.of_forall fun y t _ => (hderiv y t).smul_const (π y w))
  have hd1 := h.hasDerivAt_derivOp π (h.isSmoothVector_integrated π μ hγ w) X
  have hd2 := key.2.congr_of_eventuallyEq (Eventually.of_forall hshift)
  rw [hd1.unique hd2]
  unfold BanachRep.integrated
  congr 1
  funext y
  simp [convDeriv]
end GroundTheory.Automorphic.IsExpLieAlgebra
