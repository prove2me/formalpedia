-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.GraphTrick.memLp_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:19:49.057958+00:00
-- url     : https://prove2.me/submissions/1f7aae7b-8ec7-4031-8099-36c2195cad20

import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_73.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SqIntA
import Theorems.hex_88.hex_aa.Thm_ReciprocityTheory_ChartRestriction_DS_GraphTrick_graph_isClosed
import Theorems.hex_43.hex_fd.Thm_ReciprocityTheory_ChartRestriction_DS_GraphTrick_proj_act
import Theorems.hex_32.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_GraphTrick_bop_apply
import Theorems.hex_aa.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_GraphTrick_star_eq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.GraphTrick
variable {G : Type*} [Group G] [MeasurableSpace G] {μ : Measure G}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {ρ : G → (H →L[ℂ] H)} (hR : ∀ h : G, MeasurePreserving (fun g => g * h) μ μ)
include hR
namespace ReciprocityTheory.ChartRestriction.DS.GraphTrick
theorem _root_.solution (hone : ρ 1 = 1) (hmul : ∀ a b, ρ (a * b) = (ρ a).comp (ρ b)) (hiso : ∀ g v, ‖ρ g v‖ = ‖v‖)
    (hirr : ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ g, ∀ v ∈ S, ρ g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (w₀ x₀ : H) (hx₀ : x₀ ≠ 0) (h0 : MemLp (fun g => ⟪w₀, ρ g x₀⟫_ℂ) 2 μ) (x : H) :
    MemLp (fun g => ⟪w₀, ρ g x⟫_ℂ) 2 μ := by
  have schur : ∀ B : H →L[ℂ] H, IsSelfAdjoint B → (∀ g, Commute B (ρ g)) →
      ∃ c : ℝ, B = algebraMap ℝ (H →L[ℂ] H) c := by
    intro B hB hc
    have hker : ∀ X : H →L[ℂ] H, (∀ g, Commute X (ρ g)) → X = 0 ∨ Function.Injective X := by
      intro X hX
      have hinv : ∀ g, ∀ v ∈ LinearMap.ker (X : H →ₗ[ℂ] H), ρ g v ∈ LinearMap.ker (X : H →ₗ[ℂ] H) := by
        intro g v hv
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv ⊢
        have := congrArg (fun Y : H →L[ℂ] H => Y v) (hX g).eq
        simp only [ContinuousLinearMap.mul_apply, hv, map_zero] at this
        exact this
      rcases hirr (LinearMap.ker (X : H →ₗ[ℂ] H)) X.isClosed_ker hinv with h | h
      · right
        intro a b hab
        have hm : a - b ∈ LinearMap.ker (X : H →ₗ[ℂ] H) := by rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, hab, sub_self]
        rw [h] at hm
        exact sub_eq_zero.mp ((Submodule.mem_bot ℂ).mp hm)
      · left
        ext v
        have hv : v ∈ LinearMap.ker (X : H →ₗ[ℂ] H) := by rw [h]; trivial
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hv
        rw [hv, ContinuousLinearMap.zero_apply]
    have hcf : ∀ f : ℝ → ℝ, ∀ g, Commute (cfc f B) (ρ g) := by
      intro f g
      first
      | exact (hc g).cfc_real f
      | exact hB.commute_cfc (hc g) f
      | exact Commute.cfc_real (hc g) f
      | exact (hc g).cfc (by rw [hB.star_eq]; exact hc g) f
    have hsub : ∀ a ∈ spectrum ℝ B, ∀ b ∈ spectrum ℝ B, a = b := by
      intro a ha b hb
      by_contra hab
      wlog hlt : a < b generalizing a b
      · exact this b hb a ha (Ne.symm hab) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab))
      obtain ⟨m, hm1, hm2⟩ : ∃ m : ℝ, a < m ∧ m < b := ⟨(a + b) / 2, by linarith, by linarith⟩
      have hf : Continuous (fun x : ℝ => max (x - m) 0) := (continuous_id.sub continuous_const).max continuous_const
      have hg : Continuous (fun x : ℝ => max (m - x) 0) := (continuous_const.sub continuous_id).max continuous_const
      have hfne : cfc (fun x : ℝ => max (x - m) 0) B ≠ 0 := by
        intro h0
        have h1 : max (b - m) 0 = 0 := by
          first
          | exact (eqOn_of_cfc_eq_cfc (h0.trans (cfc_zero ℝ B).symm) (hf := hf.continuousOn) (hg := continuousOn_const) (ha := hB)) hb
          | exact (eqOn_of_cfc_eq_cfc (h0.trans (cfc_const_zero ℝ B).symm) (hf := hf.continuousOn) (hg := continuousOn_const) (ha := hB)) hb
          | exact eqOn_of_cfc_eq_cfc (h0.trans (cfc_zero (R := ℝ) B).symm) (hf := hf.continuousOn) (ha := hB) hb
          | exact eqOn_of_cfc_eq_cfc (h0.trans (cfc_const_zero (R := ℝ) B).symm) (hf := hf.continuousOn) (ha := hB) hb
        have h2 : b - m ≤ 0 := by rw [← h1]; exact le_max_left _ _
        linarith
      have hgne : cfc (fun x : ℝ => max (m - x) 0) B ≠ 0 := by
        intro h0
        have h1 : max (m - a) 0 = 0 := by
          first
          | exact (eqOn_of_cfc_eq_cfc (h0.trans (cfc_zero ℝ B).symm) (hf := hg.continuousOn) (hg := continuousOn_const) (ha := hB)) ha
          | exact (eqOn_of_cfc_eq_cfc (h0.trans (cfc_const_zero ℝ B).symm) (hf := hg.continuousOn) (hg := continuousOn_const) (ha := hB)) ha
          | exact eqOn_of_cfc_eq_cfc (h0.trans (cfc_zero (R := ℝ) B).symm) (hf := hg.continuousOn) (ha := hB) ha
          | exact eqOn_of_cfc_eq_cfc (h0.trans (cfc_const_zero (R := ℝ) B).symm) (hf := hg.continuousOn) (ha := hB) ha
        have h2 : m - a ≤ 0 := by rw [← h1]; exact le_max_left _ _
        linarith
      have hfg : cfc (fun x : ℝ => max (x - m) 0) B * cfc (fun x : ℝ => max (m - x) 0) B = 0 := by
        rw [← cfc_mul (fun x : ℝ => max (x - m) 0) (fun x : ℝ => max (m - x) 0) B
          (hf := hf.continuousOn) (hg := hg.continuousOn)]
        have h3 : (fun x : ℝ => max (x - m) 0 * max (m - x) 0) = fun _ => (0 : ℝ) := by
          funext x
          rcases le_total x m with h | h
          · rw [max_eq_right (by linarith : x - m ≤ 0), zero_mul]
          · rw [max_eq_right (by linarith : m - x ≤ 0), mul_zero]
        rw [h3]
        first
        | exact cfc_const_zero ℝ B
        | exact cfc_zero ℝ B
        | simp
      rcases hker _ (hcf (fun x : ℝ => max (x - m) 0)) with h1 | h1
      · exact hfne h1
      · apply hgne
        ext v
        apply h1
        simp only [ContinuousLinearMap.zero_apply, map_zero]
        rw [← ContinuousLinearMap.mul_apply, hfg, ContinuousLinearMap.zero_apply]
    by_cases hne : (spectrum ℝ B).Nonempty
    · obtain ⟨c, hc'⟩ := hne
      refine ⟨c, ?_⟩
      calc B = cfc (id : ℝ → ℝ) B := (cfc_id ℝ B hB).symm
        _ = cfc (fun _ : ℝ => c) B := cfc_congr (fun x hx => hsub x hx c hc')
        _ = algebraMap ℝ (H →L[ℂ] H) c := cfc_const c B hB
    · refine ⟨0, ?_⟩
      calc B = cfc (id : ℝ → ℝ) B := (cfc_id ℝ B hB).symm
        _ = cfc (fun _ : ℝ => (0 : ℝ)) B := cfc_congr (fun x hx => absurd ⟨x, hx⟩ hne)
        _ = algebraMap ℝ (H →L[ℂ] H) 0 := cfc_const 0 B hB
  haveI : CompleteSpace (graph μ ρ w₀) := (graph_isClosed ρ w₀).completeSpace_coe
  have hmemP : ∀ z, (graph μ ρ w₀).starProjection z ∈ graph μ ρ w₀ := by
    intro z
    first
    | exact Submodule.starProjection_apply_mem _ z
    | (rw [Submodule.starProjection_apply]; exact ((graph μ ρ w₀).orthogonalProjection z).2)
  have hsa : ∀ u v : WithLp 2 (H × Lp ℂ 2 μ),
      ⟪(graph μ ρ w₀).starProjection u, v⟫_ℂ = ⟪u, (graph μ ρ w₀).starProjection v⟫_ℂ := by
    intro u v
    first
    | exact Submodule.inner_starProjection_left_eq_right _ u v
    | exact Submodule.inner_starProjection_left_eq_right u v
    | (simp only [Submodule.starProjection_apply]; exact inner_orthogonalProjection_left_eq_right _ u v)
  have hsym : ∀ x y : H, ⟪bop (graph μ ρ w₀) x, y⟫_ℂ = ⟪x, bop (graph μ ρ w₀) y⟫_ℂ := by
    intro x y
    have e0 := hsa (WithLp.toLp 2 (x, (0 : Lp ℂ 2 μ))) (WithLp.toLp 2 (y, (0 : Lp ℂ 2 μ)))
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply] at e0
    have e1 : ⟪((graph μ ρ w₀).starProjection (WithLp.toLp 2 (x, (0 : Lp ℂ 2 μ)))).fst, y⟫_ℂ
        + ⟪((graph μ ρ w₀).starProjection (WithLp.toLp 2 (x, (0 : Lp ℂ 2 μ)))).snd, (0 : Lp ℂ 2 μ)⟫_ℂ
        = ⟪x, ((graph μ ρ w₀).starProjection (WithLp.toLp 2 (y, (0 : Lp ℂ 2 μ)))).fst⟫_ℂ
        + ⟪(0 : Lp ℂ 2 μ), ((graph μ ρ w₀).starProjection (WithLp.toLp 2 (y, (0 : Lp ℂ 2 μ)))).snd⟫_ℂ := e0
    simp only [inner_zero_right, inner_zero_left, add_zero] at e1
    rw [bop_apply, bop_apply]
    exact e1
  have hSA : IsSelfAdjoint (bop (graph μ ρ w₀)) := by
    show star (bop (graph μ ρ w₀)) = bop (graph μ ρ w₀)
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr hsym).symm
  have hcomm : ∀ g, Commute (bop (graph μ ρ w₀)) (ρ g) := by
    intro g
    show bop (graph μ ρ w₀) * ρ g = ρ g * bop (graph μ ρ w₀)
    refine ContinuousLinearMap.ext (fun x => ?_)
    show bop (graph μ ρ w₀) (ρ g x) = ρ g (bop (graph μ ρ w₀) x)
    have hu : (WithLp.toLp 2 (ρ g x, (0 : Lp ℂ 2 μ)) : WithLp 2 (H × Lp ℂ 2 μ))
        = act ρ hR g (WithLp.toLp 2 (x, (0 : Lp ℂ 2 μ))) := by
      show _ = WithLp.toLp 2 (ρ g x, rt hR g 0)
      rw [map_zero]
    rw [bop_apply, bop_apply, hu, proj_act hR hone hmul hiso w₀ g]
    rfl
  have hD : ∀ y : H, MemLp (fun g => ⟪w₀, ρ g (bop (graph μ ρ w₀) y)⟫_ℂ) 2 μ := by
    intro y
    have hm' : ((((graph μ ρ w₀).starProjection (WithLp.toLp 2 (y, (0 : Lp ℂ 2 μ)))).snd : G → ℂ)) =ᵐ[μ]
        fun g => ⟪w₀, ρ g ((graph μ ρ w₀).starProjection (WithLp.toLp 2 (y, (0 : Lp ℂ 2 μ)))).fst⟫_ℂ :=
      hmemP (WithLp.toLp 2 (y, (0 : Lp ℂ 2 μ)))
    rw [bop_apply]
    exact (Lp.memLp _).ae_eq hm'
  have hz : (WithLp.toLp 2 (x₀, MemLp.toLp _ h0) : WithLp 2 (H × Lp ℂ 2 μ)) ∈ graph μ ρ w₀ := by
    show ((MemLp.toLp _ h0 : Lp ℂ 2 μ) : G → ℂ) =ᵐ[μ] fun g => ⟪w₀, ρ g x₀⟫_ℂ
    exact MemLp.coeFn_toLp h0
  have hne0 : bop (graph μ ρ w₀) x₀ ≠ 0 := by
    intro hB0
    have hf0 : ((graph μ ρ w₀).starProjection (WithLp.toLp 2 (x₀, (0 : Lp ℂ 2 μ)))).fst = 0 := by
      rw [← bop_apply]
      exact hB0
    have hs0 : ((graph μ ρ w₀).starProjection (WithLp.toLp 2 (x₀, (0 : Lp ℂ 2 μ)))).snd = 0 := by
      apply Lp.ext
      have h1 : ((((graph μ ρ w₀).starProjection (WithLp.toLp 2 (x₀, (0 : Lp ℂ 2 μ)))).snd : G → ℂ)) =ᵐ[μ]
          fun g => ⟪w₀, ρ g ((graph μ ρ w₀).starProjection (WithLp.toLp 2 (x₀, (0 : Lp ℂ 2 μ)))).fst⟫_ℂ :=
        hmemP (WithLp.toLp 2 (x₀, (0 : Lp ℂ 2 μ)))
      rw [hf0] at h1
      refine h1.trans ?_
      filter_upwards [Lp.coeFn_zero ℂ 2 μ] with g hg
      rw [hg, map_zero, inner_zero_right]
      rfl
    have hPz : (graph μ ρ w₀).starProjection (WithLp.toLp 2 (x₀, MemLp.toLp _ h0))
        = WithLp.toLp 2 (x₀, MemLp.toLp _ h0) := by
      first
      | exact Submodule.starProjection_eq_self_iff.mpr hz
      | exact (Submodule.starProjection_eq_self_iff _).mpr hz
      | (rw [Submodule.starProjection_apply, Submodule.orthogonalProjection_mem_subspace_eq_self ⟨_, hz⟩])
    have e0 := hsa (WithLp.toLp 2 (x₀, (0 : Lp ℂ 2 μ))) (WithLp.toLp 2 (x₀, MemLp.toLp _ h0))
    rw [hPz, WithLp.prod_inner_apply, WithLp.prod_inner_apply] at e0
    have e1 : ⟪((graph μ ρ w₀).starProjection (WithLp.toLp 2 (x₀, (0 : Lp ℂ 2 μ)))).fst, x₀⟫_ℂ
        + ⟪((graph μ ρ w₀).starProjection (WithLp.toLp 2 (x₀, (0 : Lp ℂ 2 μ)))).snd, MemLp.toLp _ h0⟫_ℂ
        = ⟪x₀, x₀⟫_ℂ + ⟪(0 : Lp ℂ 2 μ), MemLp.toLp _ h0⟫_ℂ := e0
    rw [hf0, hs0] at e1
    simp only [inner_zero_left, add_zero] at e1
    exact hx₀ (inner_self_eq_zero.mp e1.symm)
  obtain ⟨c, hc⟩ := schur (bop (graph μ ρ w₀)) hSA hcomm
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hne0
    rw [hc, map_zero, ContinuousLinearMap.zero_apply]
  have hx : bop (graph μ ρ w₀) (c⁻¹ • x) = x := by
    rw [hc, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
      smul_smul, mul_inv_cancel₀ hc0, one_smul]
  have hfin := hD (c⁻¹ • x)
  rw [hx] at hfin
  exact hfin
end ReciprocityTheory.ChartRestriction.DS.GraphTrick
