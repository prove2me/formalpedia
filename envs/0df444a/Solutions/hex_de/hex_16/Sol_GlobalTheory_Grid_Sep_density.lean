-- Prove2me | solution 1 for GlobalTheory.Grid.Sep.density
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:47:39.263414+00:00
-- url     : https://prove2.me/submissions/ca9fe6d6-1855-4137-b9a6-650ad7d5f96a

import Mathlib
import Definitions.hex_f3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SobolevContinuousFormGardingVector
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_4b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HilbertSchurUnitaryIrreducibleScalar
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicitySpaceEqZeroOfApplyNonzeroTensorZero
import Definitions.hex_11.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultTEqZero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
import Theorems.hex_cf.hex_30.Thm_GlobalTheory_hilbert_schur
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR.Mult GlobalTheory.SmVec MeasureTheory Matrix
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Grid GlobalTheory.Grid.Sep
namespace GlobalTheory.Grid.Sep
theorem _root_.solution {G H ι : Type} [Group G] [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* (H →L[ℂ] H)) (hn : ∀ g v, ‖π g v‖ = ‖v‖)
    (hi : ∀ S : Submodule ℂ H, IsClosed (S : Set H) → (∀ g, ∀ v ∈ S, π g v ∈ S) → S = ⊥ ∨ S = ⊤)
    (L : ι → (H →L[ℂ] ℂ)) (v : ι → H) (h : ∀ g, ∑ i, L i (π g (v i)) = 0) (A : H →ₗ[ℂ] H) :
    ∑ i, L i (A (v i)) = 0 := by
  classical
  have key : ∀ T : H →L[ℂ] H, ∑ i, L i (T (v i)) = 0 := by
    intro T
    let e := PiLp.continuousLinearEquiv (p := 2) (𝕜 := ℂ) (β := fun _ : ι => H)
    let amp : (H →L[ℂ] H) → (PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H)) := fun B =>
      e.symm.toContinuousLinearMap ∘L
        (ContinuousLinearMap.pi fun i => B ∘L ContinuousLinearMap.proj i) ∘L e.toContinuousLinearMap
    have hamp : ∀ B x i, (amp B x).ofLp i = B (x.ofLp i) := fun _ _ _ => rfl
    let ξ : PiLp 2 (fun _ : ι => H) := WithLp.toLp 2 v
    have hξ : ∀ i, ξ.ofLp i = v i := fun _ => rfl
    let S0 : Submodule ℂ (PiLp 2 (fun _ : ι => H)) := Submodule.span ℂ (Set.range fun g => amp (π g) ξ)
    let S := S0.topologicalClosure
    have : CompleteSpace S := S0.isClosed_topologicalClosure.completeSpace_coe
    have hmul : ∀ g g' x, amp (π (g * g')) x = amp (π g) (amp (π g') x) := by
      intro g g' x
      refine (WithLp.ext_iff 2).2 (funext fun i => ?_)
      simp only [hamp, map_mul, ContinuousLinearMap.mul_apply]
    have hone : ∀ x, amp (π 1) x = x := by
      intro x
      refine (WithLp.ext_iff 2).2 (funext fun i => ?_)
      simp only [hamp, map_one, ContinuousLinearMap.one_apply]
    have hS0 : ∀ g, S0 ≤ S0.comap (amp (π g)).toLinearMap := by
      intro g
      rw [Submodule.span_le]
      rintro _ ⟨g', rfl⟩
      show amp (π g) (amp (π g') ξ) ∈ S0
      rw [← hmul]
      exact Submodule.subset_span ⟨g * g', rfl⟩
    have hS : ∀ g, ∀ x ∈ S, amp (π g) x ∈ S := by
      intro g x hx
      have h1 : S0 ≤ S.comap (amp (π g)).toLinearMap := fun y hy => S0.le_topologicalClosure (hS0 g hy)
      have h2 : IsClosed ((S.comap (amp (π g)).toLinearMap : Submodule ℂ _) : Set (PiLp 2 (fun _ : ι => H))) :=
        S0.isClosed_topologicalClosure.preimage (amp (π g)).continuous
      exact Submodule.topologicalClosure_minimal S0 h1 h2 hx
    have hinH : ∀ g (a b : H), ⟪π g a, π g b⟫_ℂ = ⟪a, b⟫_ℂ := fun g a b =>
      ({ toLinearMap := (π g).toLinearMap, norm_map' := hn g } : H →ₗᵢ[ℂ] H).inner_map_map a b
    have hin : ∀ g (x y : PiLp 2 (fun _ : ι => H)), ⟪amp (π g) x, amp (π g) y⟫_ℂ = ⟪x, y⟫_ℂ := by
      intro g x y
      simp only [PiLp.inner_apply, hamp, hinH]
    have hback : ∀ g x, amp (π g) (amp (π g⁻¹) x) = x := by
      intro g x
      rw [← hmul, mul_inv_cancel, hone]
    have hP : ∀ g x, S.starProjection (amp (π g) x) = amp (π g) (S.starProjection x) := by
      intro g x
      have h1 : amp (π g) (S.starProjection x) ∈ S := hS g _ (S.starProjection_apply_mem x)
      have h2 : amp (π g) (x - S.starProjection x) ∈ Sᗮ := by
        rw [Submodule.mem_orthogonal]
        intro u hu
        rw [← hback g u, hin]
        exact Submodule.inner_right_of_mem_orthogonal (hS _ u hu) (S.sub_starProjection_mem_orthogonal x)
      have h3 : amp (π g) x = amp (π g) (S.starProjection x) + amp (π g) (x - S.starProjection x) := by
        rw [← map_add, add_sub_cancel]
      rw [h3, map_add, Submodule.starProjection_eq_self_iff.2 h1,
        (Submodule.starProjection_apply_eq_zero_iff S).2 h2, add_zero]
    have hcomp : ∀ i j, ∃ c : ℂ, ∀ y : H,
        (S.starProjection (WithLp.toLp 2 (Pi.single j y))).ofLp i = c • y := by
      intro i j
      let Q : H →L[ℂ] H := (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : ι => H) i) ∘L S.starProjection ∘L
        e.symm.toContinuousLinearMap ∘L ContinuousLinearMap.single (R := ℂ) (φ := fun _ : ι => H) j
      have hQ : ∀ y, Q y = (S.starProjection (WithLp.toLp 2 (Pi.single j y))).ofLp i := fun _ => rfl
      obtain ⟨c, hc⟩ := GlobalTheory.hilbert_schur H G π hn hi Q (by
        intro g
        refine ContinuousLinearMap.ext fun y => ?_
        simp only [ContinuousLinearMap.mul_apply, hQ]
        have h4 : WithLp.toLp 2 (Pi.single j (π g y)) = amp (π g) (WithLp.toLp 2 (Pi.single j y)) := by
          refine (WithLp.ext_iff 2).2 (funext fun k => ?_)
          rw [hamp]
          by_cases hk : k = j
          · subst hk; simp
          · simp [hk]
        rw [h4, hP, hamp])
      exact ⟨c, fun y => by rw [← hQ, hc]; simp⟩
    choose c hc using hcomp
    have hPz : ∀ (z : PiLp 2 (fun _ : ι => H)) i, (S.starProjection z).ofLp i = ∑ j, c i j • z.ofLp j := by
      intro z i
      have hz : z = ∑ j, WithLp.toLp 2 (Pi.single j (z.ofLp j)) := by
        refine (WithLp.ext_iff 2).2 (funext fun k => ?_)
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        simp [Pi.single_apply]
      conv_lhs => rw [hz]
      rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => hc i j _
    have hPT : ∀ z, S.starProjection (amp T z) = amp T (S.starProjection z) := by
      intro z
      refine (WithLp.ext_iff 2).2 (funext fun i => ?_)
      rw [hPz, hamp, hPz, map_sum]
      simp only [hamp, map_smul]
    have hξS : ξ ∈ S := S0.le_topologicalClosure (Submodule.subset_span ⟨1, hone ξ⟩)
    have hTξ : amp T ξ ∈ S := by
      rw [← Submodule.starProjection_eq_self_iff.2 hξS, ← hPT]
      exact S.starProjection_apply_mem _
    let Φ : PiLp 2 (fun _ : ι => H) →L[ℂ] ℂ := ∑ i, (L i) ∘L (PiLp.proj (p := 2) (𝕜 := ℂ) (β := fun _ : ι => H) i)
    have hΦ : ∀ z, Φ z = ∑ i, L i (z.ofLp i) := by
      intro z
      simp only [Φ, ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_comp',
        Function.comp_apply]
      rfl
    have hker : S ≤ LinearMap.ker (Φ : PiLp 2 (fun _ : ι => H) →ₗ[ℂ] ℂ) := by
      refine Submodule.topologicalClosure_minimal S0 ?_ Φ.isClosed_ker
      rw [Submodule.span_le]
      rintro _ ⟨g, rfl⟩
      show Φ (amp (π g) ξ) = 0
      rw [hΦ]
      simpa only [hamp, hξ] using h g
    have h5 : Φ (amp T ξ) = 0 := hker hTξ
    rw [hΦ] at h5
    simpa only [hamp, hξ] using h5
  let Wv : Submodule ℂ H := Submodule.span ℂ (Set.range v)
  have : FiniteDimensional ℂ Wv := FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  have : CompleteSpace Wv := FiniteDimensional.complete ℂ Wv
  let B : H →L[ℂ] H := (LinearMap.toContinuousLinearMap (A ∘ₗ Wv.subtype)) ∘L Wv.orthogonalProjectionOnto
  have hB : ∀ i, B (v i) = A (v i) := by
    intro i
    have hv : v i ∈ Wv := Submodule.subset_span ⟨i, rfl⟩
    show A (Wv.subtype (Wv.orthogonalProjectionOnto (v i))) = A (v i)
    rw [show v i = ((⟨v i, hv⟩ : Wv) : H) from rfl, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    rfl
  simpa only [hB] using key B
end GlobalTheory.Grid.Sep
