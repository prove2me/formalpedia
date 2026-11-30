-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_Sw_AbsSt_vacOut_of__3ee9c9b3de2a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:37:07.337307+00:00
-- url     : https://prove2.me/submissions/317dd6bc-0282-473e-862f-2390a659d837

import Mathlib
import Definitions.hex_3e.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RootsBound
import Definitions.hex_a4.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_CompactUnitaryT2Space
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_47.hex_d2.Thm_GlobalTheory_Cont_HolValueAt_div
import Theorems.hex_96.hex_21.Thm_GlobalTheory_Cont_IsExtAt_div
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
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
import Theorems.hex_b2.hex_5e.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_core
import Theorems.hex_c9.hex_db.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_eventually_mem_ne
import Theorems.hex_b8.hex_65.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_lam_cont
import Theorems.hex_08.hex_cd.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_lam_local
import Theorems.hex_5f.hex_a6.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_roots_bound
import Theorems.hex_58.hex_f4.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_top_E
import Theorems.hex_21.hex_33.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_top_hol
import Theorems.hex_30.hex_2c.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_top_linear
import Theorems.hex_0f.hex_e3.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_top_sing
import Theorems.hex_64.hex_32.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_top_theta
import Theorems.hex_8a.hex_b4.Thm_PositivityTheory_Rg_Sw_AbsSt_banachHol
import Theorems.hex_91.hex_0c.Thm_PositivityTheory_Rg_Sw_AbsSt_dslopeFam
import Theorems.hex_3a.hex_83.Thm_PositivityTheory_Rg_Sw_AbsSt_factorL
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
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


section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
namespace PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt.Vac
private theorem vacOut_of'_lemma (n : ℕ) : CompactSpace (KR n) := by
  have hb : ∀ g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ, Matrix.conjTranspose g * g = 1 → ∀ i j, ‖g i j‖ ≤ 1 := by
    intro g hg i j
    exact entry_norm_bound_of_unitary (Matrix.mem_unitaryGroup_iff'.mpr hg) i j
  have hS : IsCompact {g : M2 n | InG g ∧ Matrix.conjTranspose g * g = 1} := by
    have hbox : IsCompact (Set.pi univ fun _ : Fin n ⊕ Fin n => Set.pi univ fun _ : Fin n ⊕ Fin n => Metric.closedBall (0 : ℂ) 1) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
    refine hbox.of_isClosed_subset ?_ ?_
    · refine IsClosed.inter ?_ ?_
      · exact isClosed_eq ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul continuous_id) continuous_const
      · exact isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id) continuous_const
    · intro g hg i _ j _
      simpa using hb g hg.2 i j
  have hcl : IsClosed (range fun k : KR n => mR (k : GR n)) := by
    convert hS.isClosed using 1
    ext g
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k.1.2, k.2.2⟩
    · rintro ⟨hG, hg⟩
      let u : GL (Fin n ⊕ Fin n) ℂ := ⟨g, Matrix.conjTranspose g, mul_eq_one_comm.mp hg, hg⟩
      exact ⟨⟨⟨u, hG⟩, ⟨hG, hg⟩⟩, rfl⟩
  constructor
  rw [(kr_inducing n).isCompact_iff, Set.image_univ]
  refine hS.of_isClosed_subset hcl ?_
  rintro _ ⟨k, rfl⟩
  exact ⟨k.1.2, k.2.2⟩
end PositivityTheory.Rg.Sw.AbsSt
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt.Vac
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution (hD : CayleyBlocksInvertible) (hLO : LocOp) (hHP : HolParam) (hTS : ThSph) : VacOut := by
  intro m n ε c t p q e sL ρ hL hGS G _ _ _ _ _ _ Pp Γ ι s₀ Ht sec I Λ hG
  haveI := vacOut_of'_lemma n
  letI : MeasurableSpace (KR n) := borel _
  haveI : BorelSpace (KR n) := ⟨rfl⟩
  let μ : Measure (KR n) := Measure.haarMeasure ⊤
  haveI : μ.IsHaarMeasure := by infer_instance
  haveI : IsProbabilityMeasure μ := ⟨by simpa using Measure.haarMeasure_self (G := KR n) (K₀ := ⊤)⟩
  obtain ⟨ψ, a, b, nb, cz, hψ, hnb, hnbc, hcz, hcz0, hid⟩ := hLO n p q e hGS μ
  obtain ⟨U, d, E, σ, hU, hR, hs, hd, hEd, hEc, hEi, hEs⟩ := hG.eis
  have hψc := hψ.1
  have hψs := hψ.2.1
  obtain ⟨d1, hdd, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd d hd s₀
  have hd1 : Polynomial.eval s₀ d1 ≠ 0 := fun h => hnd (Polynomial.dvd_iff_isRoot.mpr h)
  set k₀ := d.rootMultiplicity s₀
  have hdeval : ∀ z, Polynomial.eval z d = (z - s₀) ^ k₀ * Polynomial.eval z d1 := by
    intro z
    conv_lhs => rw [hdd]
    simp [Polynomial.eval_mul, Polynomial.eval_pow]
  have hTE : ∀ z ∈ U, ∀ g, Vac.Top μ ι p q e a b nb ψ (E z) g = cz (z - s₀) * E z g :=
    top_E μ hL hG hD hHP hnbc hψc hψs hcz hid hU hR hd hEd hEc hEs
  have hTI : ∀ g, Vac.Top μ ι p q e a b nb ψ (I 1) g = cz 0 * I 1 g :=
    top_theta μ hD hG.ιcont hnbc hψc hψs hid (I 1) hG.Icont
      (fun g y => hTS m n ε c t p q e sL ρ hL G Pp Γ ι s₀ Ht sec I Λ hG μ g y)
  have hloc := lam_local banachHol factorL hG hU hR hs hd hEd hEc hEi (fun z hz g => (hEs z hz).2 g)
  have hloc' : ∀ l ∈ Λ, ∃ H : ℂ → ℂ, ContinuousAt H s₀ ∧ H s₀ = l (I 1) ∧
      ∀ᶠ z in 𝓝[≠] s₀, l (E z) = (z - s₀) ^ k₀ * Polynomial.eval z d1 * H z := by
    intro l hl
    obtain ⟨H, hHa, hH0, hHe⟩ := hloc l hl
    refine ⟨H, hHa.continuousAt, hH0, ?_⟩
    filter_upwards [hHe] with z hz
    rw [hz, hdeval]
  obtain ⟨Ek, hEkc, hEkd, hEk, hEk0⟩ := core Γ Λ (Vac.Top μ ι p q e a b nb ψ) (I 1) s₀ U hU hs E cz k₀
    (fun z => Polynomial.eval z d1) dslopeFam hcz.continuous hcz0 (Polynomial.continuous d1).continuousAt
    hG.Λadd (fun l hl F hFc hFd hFi => lam_cont banachHol factorL hG l hl hU hs F hFc hFd hFi) hloc'
    (fun F hF hFi hΛ g => top_sing μ hG hψ hnb F hF hFi hΛ g)
    (fun a' F F' hF hF' g => top_linear μ hD hG.ιcont hnbc hψc hψs F F' hF hF' a' g)
    hG.Icont hG.Ileft hTI
    (fun F hFc hFd g => (top_hol μ hD hHP hG.ιcont hnbc hψc hψs hU F hFc hFd g).continuousOn)
    hEc hEd hEi hTE
  have hnear : ∀ᶠ z in 𝓝 s₀, z ∈ U ∧ Polynomial.eval z d1 ≠ 0 :=
    (show ∀ᶠ z in 𝓝 s₀, z ∈ U from hU.mem_nhds hs).and
      ((Polynomial.continuous d1).continuousAt.eventually_ne hd1)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hsub : Metric.ball s₀ r ⊆ U := fun z hz => (hball hz).1
  have hFd : ∀ g, DifferentiableOn ℂ (fun z => Ek z g / Polynomial.eval z d1) (Metric.ball s₀ r) :=
    fun g => ((hEkd g).mono hsub).div (Polynomial.differentiable d1).differentiableOn
      (fun z hz => (hball hz).2)
  obtain ⟨σ2, hσ2⟩ := roots_bound d hd
  have hmain : ∀ g, ∀ z ∈ Metric.ball s₀ r, GlobalTheory.Cont.HolValueAt
      (fun w => GlobalTheory.Eis.cosetSum Pp Γ (fun x => ((Ht x : ℝ) : ℂ) ^ (w - s₀) * sec 1 x) g) z
      (Ek z g / Polynomial.eval z d1) := by
    intro g z hz
    have hext : GlobalTheory.Cont.IsExtAt
        (fun w => GlobalTheory.Eis.cosetSum Pp Γ (fun x => ((Ht x : ℝ) : ℂ) ^ (w - s₀) * sec 1 x) g) z
        (fun w => E w g / Polynomial.eval w d) := by
      refine ⟨U, hsub hz, hR, ?_, ?_⟩
      · intro w hw
        exact (((hEd g).analyticAt (hU.mem_nhds hw)).meromorphicAt).div
          ((Polynomial.differentiable d).analyticAt w).meromorphicAt
      · refine ⟨max σ σ2, fun w hw => ?_⟩
        have hw1 : σ < w.re := lt_of_le_of_lt (le_max_left _ _) hw
        have hw2 : σ2 < w.re := lt_of_le_of_lt (le_max_right _ _) hw
        show E w g / Polynomial.eval w d = _
        rw [(hEs w hw1).2 g, mul_div_cancel_left₀ _ (hσ2 w hw2)]
    rw [hext.holValueAt_iff]
    have hFc : ContinuousAt (fun w => Ek w g / Polynomial.eval w d1) z :=
      (hFd g).continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hz)
    refine (hFc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    have hev : ∀ᶠ w in 𝓝[≠] z, w ∈ Metric.ball s₀ r ∧ w ≠ s₀ := by
      by_cases hzs : z = s₀
      · subst hzs
        exact eventually_mem_ne z _ Metric.isOpen_ball hz
      · exact nhdsWithin_le_nhds ((Metric.isOpen_ball.inter isOpen_ne).mem_nhds ⟨hz, hzs⟩)
    filter_upwards [hev] with w hw
    have hpow : (w - s₀) ^ k₀ ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hw.2)
    show Ek w g / Polynomial.eval w d1 = E w g / Polynomial.eval w d
    rw [hEk w (hsub hw.1) g, hdeval w, mul_div_mul_left _ _ hpow]
  have hval : ∀ g, Ek s₀ g / Polynomial.eval s₀ d1 = I 1 g := fun g => by
    rw [hEk0 g, mul_div_cancel_left₀ _ hd1]
  refine ⟨r, 0, fun z g => Ek z g / Polynomial.eval z d1, hr, subset_union_right, ?_, hFd, hval, ?_, hmain⟩
  · exact (hEkc.mono (prod_mono hsub subset_rfl)).div
      ((Polynomial.continuous d1).comp continuous_fst).continuousOn (fun y hy => (hball hy.1).2)
  · intro g
    have h0 := hmain g s₀ (Metric.mem_ball_self hr)
    rwa [hval g] at h0
end PositivityTheory.Rg.Sw.AbsSt
