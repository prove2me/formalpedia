-- Prove2me | solution 1 for PositivityTheory.RgBcC.VC.nAvg_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:46:42.17594+00:00
-- url     : https://prove2.me/submissions/4a025ad7-f327-4c4a-b46f-79cd3c420f64

import Definitions.hex_34.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_IntSmooth
import Definitions.hex_07.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_SecondCountableG
import Theorems.hex_b3.hex_93.Thm_PositivityTheory_RgBcC_VC_NAvgH_lg_mul_le
import Theorems.hex_b0.hex_45.Thm_PositivityTheory_RgBcC_VC_NAvgH_lg_inv
import Theorems.hex_b6.hex_07.Thm_PositivityTheory_RgBcC_VC_NAvgH_isOpen_GLs
import Theorems.hex_13.hex_15.Thm_PositivityTheory_RgBcC_VC_NAvgH_continuousAt_lg
import Theorems.hex_07.hex_c4.Thm_PositivityTheory_RgBcC_VC_NAvgH_mem_GLsG
import Theorems.hex_d5.hex_49.Thm_PositivityTheory_RgBcC_VC_NAvgH_mem_GLs_mul
import Theorems.hex_ea.hex_2d.Thm_PositivityTheory_RgBcC_VC_NAvgH_secondCountable_G
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
noncomputable section
open MeasureTheory Matrix Finset Topology
open scoped ContDiff ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.VC
open PositivityTheory.RgBcC PositivityTheory.RgBcC.VC.NAvgH
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PositivityTheory.RgBcC.VC
theorem _root_.solution (hIS : IntSmooth) (hLg : LgCpt) (hNU : NilUni) : NAvg := by
  intro n _ _ E W₁ W₂ hW N hN ν _ φ hφ hφR
  obtain ⟨R, hR⟩ := hφR
  obtain ⟨hNc, hinv⟩ := hNU n W₁ W₂ hW N hN
  haveI := hinv ν
  haveI : SecondCountableTopology (G n) := secondCountable_G
  haveI : SecondCountableTopology N := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨hφs, hφk⟩ := hφ
  have hφc : ContinuousOn φ (GLs n) := hφs.continuousOn
  have hmem : ∀ u : N, ∀ x ∈ GLs n, ((u : G n) : Mat n) * x ∈ GLs n :=
    fun u x hx => mem_GLs_mul (mem_GLsG _) hx
  have hlgu : ∀ u x : Mat n, x ∈ GLs n → lg u ≤ lg (u * x) + lg x := by
    intro u x hx
    have h := lg_mul_le (u * x) x⁻¹
    rwa [Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.mpr hx), lg_inv x hx] at h
  have cpt : ∀ c : ℝ, IsCompact {u : N | lg ((u : G n) : Mat n) ≤ c} := fun c =>
    hNc.isClosedEmbedding_subtypeVal.isCompact_preimage (hLg n c)
  have hsupp : ∀ x₀ ∈ GLs n, ∃ U ∈ 𝓝 x₀, ∃ K : Set N, IsCompact K ∧
      ∀ u ∉ K, ∀ x ∈ U, φ (((u : G n) : Mat n) * x) = 0 := by
    intro x₀ hx₀
    refine ⟨GLs n ∩ lg ⁻¹' Set.Iio (lg x₀ + 1),
      Filter.inter_mem (isOpen_GLs.mem_nhds hx₀)
        ((continuousAt_lg x₀ hx₀).preimage_mem_nhds (Iio_mem_nhds (by linarith))),
      _, cpt (R + lg x₀ + 1), ?_⟩
    intro u hu x hx
    have hu' : ¬ lg ((u : G n) : Mat n) ≤ R + lg x₀ + 1 := hu
    have h1 := hlgu ((u : G n) : Mat n) x hx.1
    have h2 : lg x < lg x₀ + 1 := hx.2
    exact hR _ (hmem u x hx.1) (by linarith [lt_of_not_ge hu'])
  have hint : ∀ x ∈ GLs n, Integrable (fun u : N => φ (((u : G n) : Mat n) * x)) ν := by
    intro x hx
    obtain ⟨U, hU, K, hK, hKz⟩ := hsupp x hx
    have hc : Continuous (fun u : N => φ (((u : G n) : Mat n) * x)) :=
      hφc.comp_continuous (by fun_prop) (fun u => hmem u x hx)
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK (fun u hu => hKz u hu x (mem_of_mem_nhds hU)))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hmaps : ∀ U : Mat n, U ∈ GLs n → Set.MapsTo (lmulL U) (GLs n) (GLs n) :=
      fun U hU x hx => mem_GLs_mul hU hx
    have hle : ∀ m : ℕ, ((m : ℕ∞ω) ≤ ∞) := fun m => by exact_mod_cast le_top
    have hD : ∀ m : ℕ, ContinuousOn (iteratedFDeriv ℝ m φ) (GLs n) := fun m =>
      (hφs.continuousOn_iteratedFDerivWithin (hle m) isOpen_GLs.uniqueDiffOn).congr
        (fun x hx => (iteratedFDerivWithin_of_isOpen m isOpen_GLs hx).symm)
    have hform : ∀ (m : ℕ) (U : Mat n), U ∈ GLs n → ∀ x ∈ GLs n,
        iteratedFDeriv ℝ m (φ ∘ ⇑(lmulL U)) x =
          (iteratedFDeriv ℝ m φ (lmulL U x)).compContinuousLinearMap (fun _ => lmulL U) := by
      intro m U hU x hx
      have hopen : IsOpen (⇑(lmulL U) ⁻¹' GLs n) := isOpen_GLs.preimage (lmulL U).continuous
      have hgx : lmulL U x ∈ GLs n := hmaps U hU hx
      have hx' : x ∈ ⇑(lmulL U) ⁻¹' GLs n := hgx
      have h1 := (lmulL U).iteratedFDerivWithin_comp_right hφs isOpen_GLs.uniqueDiffOn
        hopen.uniqueDiffOn hgx (hle m)
      have e1 := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := φ ∘ ⇑(lmulL U)) m hopen hx'
      have e2 := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := φ) m isOpen_GLs hgx
      rw [← e1, ← e2]
      exact h1
    have hUc : Continuous (fun p : N × Mat n => ((p.1 : G n) : Mat n)) := by fun_prop
    have hUx : Continuous (fun p : N × Mat n => ((p.1 : G n) : Mat n) * p.2) := by fun_prop
    have key := hIS n N ν E.V (fun u => φ ∘ ⇑(lmulL ((u : G n) : Mat n)))
      (fun u => hφs.comp (lmulL ((u : G n) : Mat n)).contDiff.contDiffOn (hmaps _ (mem_GLsG _)))
      (fun m => by
        let C := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
          (fun _ : Fin m => Mat n) (fun _ : Fin m => Mat n) E.V
        have hC : Continuous (fun p : N × Mat n => C (fun _ => lmulL ((p.1 : G n) : Mat n))) :=
          C.cont.comp (continuous_pi fun _ => lmulL.continuous.comp hUc)
        have hDp : ContinuousOn
            (fun p : N × Mat n => iteratedFDeriv ℝ m φ (lmulL ((p.1 : G n) : Mat n) p.2))
            (Set.univ ×ˢ GLs n) :=
          (hD m).comp hUx.continuousOn (fun p hp => hmem p.1 p.2 hp.2)
        refine (hC.continuousOn.clm_apply hDp).congr (fun p hp => ?_)
        exact (hform m _ (mem_GLsG _) p.2 hp.2).trans rfl)
      hsupp
    exact key
  · intro g hg k
    have e : ∀ u : N, φ (((u : G n) : Mat n) * (g * ↑k)) = E.ρ k⁻¹ (φ (((u : G n) : Mat n) * g)) := by
      intro u
      rw [← Matrix.mul_assoc]
      exact hφk _ (hmem u g hg) k
    show ∫ u : N, φ (((u : G n) : Mat n) * (g * ↑k)) ∂ν = E.ρ k⁻¹ (∫ u : N, φ (((u : G n) : Mat n) * g) ∂ν)
    rw [integral_congr_ae (Filter.Eventually.of_forall e)]
    exact ContinuousLinearMap.integral_comp_comm _ (hint g hg)
  · intro u₀ hu₀ x hx
    have hu₁ : u₀ ∈ N := by
      rw [← SetLike.mem_coe, hN]
      exact hu₀
    set u₁ : N := ⟨u₀, hu₁⟩ with hu₁def
    have key : ∀ f : N → E.V, ∫ u, f (u * u₁) ∂ν = ∫ u, f u ∂ν := by
      intro f
      rw [← integral_inv_eq_self (fun u => f (u * u₁)) ν]
      have hre : ∀ u : N, f (u⁻¹ * u₁) = (fun v => f v⁻¹) (u₁⁻¹ * u) := fun u => by
        simp [_root_.mul_inv_rev]
      simp_rw [hre]
      rw [integral_mul_left_eq_self (fun v => f v⁻¹) u₁⁻¹, integral_inv_eq_self f ν]
    show ∫ u : N, φ (((u : G n) : Mat n) * ((u₀ : Mat n) * x)) ∂ν = ∫ u : N, φ (((u : G n) : Mat n) * x) ∂ν
    rw [← key (fun u => φ (((u : G n) : Mat n) * x))]
    congr 1
    ext u
    simp [hu₁def, Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]
end PositivityTheory.RgBcC.VC
