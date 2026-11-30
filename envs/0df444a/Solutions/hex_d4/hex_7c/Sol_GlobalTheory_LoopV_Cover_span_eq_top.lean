-- Prove2me | solution 1 for GlobalTheory.LoopV.Cover.span_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:57:15.799466+00:00
-- url     : https://prove2.me/submissions/25df0adb-ca8c-4aaf-8c7d-2e3e28facf3a

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_93.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoveringSetExpLieLatticeRootGroup
import Theorems.hex_b6.hex_11.Thm_GlobalTheory_LoopV_Cover_separated
import Theorems.hex_14.hex_10.Thm_GlobalTheory_LoopV_Cover_countable_of_discrete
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
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open MeasureTheory Set
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cover
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
namespace GlobalTheory.LoopV.Cover
theorem _root_.solution (Λ : Submodule ℤ E) [DiscreteTopology Λ] (Ω₀ : Set E)
    (h : IsAddFundamentalDomain Λ Ω₀ μ) (hf : μ Ω₀ ≠ ⊤) :
    Submodule.span ℝ (Λ : Set E) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf0, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  obtain ⟨e, he⟩ : ∃ e, f e = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
      by_contra hc; push Not at hc; exact hf0 (LinearMap.ext hc)
    exact ⟨(f v)⁻¹ • v, by simp [hv]⟩
  have hfc : Continuous f := f.continuous_of_finiteDimensional
  obtain ⟨δ, hδ, hsep⟩ := separated Λ ⊥ bot_le
  let P : E →ₗ[ℝ] E := LinearMap.id - f.smulRight e
  have hP : ∀ c, P c = c - f c • e := fun c => rfl
  have hPc : Continuous P := P.continuous_of_finiteDimensional
  let s : Set E := P ⁻¹' Metric.ball 0 δ
  have hso : IsOpen s := Metric.isOpen_ball.preimage hPc
  have hs : μ s = ⊤ := by
    by_contra hs
    let t : ℕ → Set E := fun n => s ∩ {c | (n : ℝ) < f c}
    have hto : ∀ n, IsOpen (t n) := fun n => hso.inter (isOpen_lt continuous_const hfc)
    have hanti : Antitone t := fun n m hnm c hc =>
      ⟨hc.1, lt_of_le_of_lt (Nat.cast_le.2 hnm : (n : ℝ) ≤ m) hc.2⟩
    have hT := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hto n).measurableSet.nullMeasurableSet)
      hanti ⟨0, ne_top_of_le_ne_top hs (measure_mono inter_subset_left)⟩
    have hemp : (⋂ n, t n) = ∅ := by
      refine eq_empty_of_forall_notMem fun c hc => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge (f c)
      exact absurd (mem_iInter.1 hc n).2 (not_lt.2 hn)
    have hconst : ∀ n, μ (t n) = μ (t 0) := fun n => by
      have : t 0 = (fun c => c + (n : ℝ) • e) ⁻¹' t n := by
        ext c
        have : P (c + (n : ℝ) • e) = P c := by simp [hP, he, add_smul]
        simp [t, s, this, he]
      rw [this, measure_preimage_add_right]
    rw [hemp, measure_empty, show (⇑μ ∘ t) = fun _ => μ (t 0) from funext hconst] at hT
    have h0 : μ (t 0) = 0 := tendsto_nhds_unique tendsto_const_nhds hT
    refine ((hto 0).measure_pos μ ⟨e, ?_, ?_⟩).ne' h0
    · simp [s, hP, he, hδ]
    · simp [he]
  have := countable_of_discrete Λ
  have : Countable Λ.toAddSubgroup := this
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (L := Λ.toAddSubgroup) (μ := μ) (F := Ω₀) (s := s) h
    (fun x hx => by simpa [s] using hx) ((convex_ball 0 δ).linear_preimage P)
    (by rw [hs]; exact ENNReal.mul_lt_top hf.lt_top (by simp [lt_top_iff_ne_top]))
  have hfx : f x = 0 := hker (Submodule.subset_span x.2)
  have : (x : E) ∈ (⊥ : Submodule ℝ E) := hsep x x.2 0 (by simp) (by simpa [s, hP, hfx] using hx)
  exact hx0 (Subtype.ext (by simpa using this))
end GlobalTheory.LoopV.Cover
