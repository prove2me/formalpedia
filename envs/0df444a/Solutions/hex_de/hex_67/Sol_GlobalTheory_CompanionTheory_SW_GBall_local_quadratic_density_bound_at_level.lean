-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.GBall.local_quadratic_density_bound_at_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:11:43.920006+00:00
-- url     : https://prove2.me/submissions/98b341c3-4efe-4aeb-a128-7df37fe3e799

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_16.hex_2f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityNearOneStatement
import Definitions.hex_d5.hex_a4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardLocalHaarPropertiesStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_75.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityBoundNonzero
import Theorems.hex_95.hex_d0.Thm_GlobalTheory_CompanionTheory_SW_GBall_exists_unif
import Theorems.hex_99.hex_57.Thm_GlobalTheory_CompanionTheory_SW_GBall_q_smul
import Theorems.hex_4d.hex_2d.Thm_GlobalTheory_CompanionTheory_SW_GBall_borel_Fv
import Theorems.hex_64.hex_d0.Thm_GlobalTheory_CompanionTheory_SW_GBall_pi_scale
import Theorems.hex_9d.hex_bf.Thm_GlobalTheory_CompanionTheory_SW_GBall_lam_scale
import Theorems.hex_7e.hex_bd.Thm_GlobalTheory_CompanionTheory_SW_GBall_meas_prim
import Theorems.hex_92.hex_2c.Thm_GlobalTheory_CompanionTheory_SW_GBall_pi_ne_zero
import Theorems.hex_27.hex_0a.Thm_GlobalTheory_CompanionTheory_SW_GBall_div_int
import Theorems.hex_42.hex_bd.Thm_GlobalTheory_CompanionTheory_SW_GBall_pi_mul_lt
import Theorems.hex_69.hex_06.Thm_GlobalTheory_CompanionTheory_SW_GBall_val_pp
import Theorems.hex_9a.hex_a2.Thm_GlobalTheory_CompanionTheory_SW_GBall_q_nonprim
import Theorems.hex_d1.hex_59.Thm_GlobalTheory_CompanionTheory_SW_GBall_bound_step
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_fd.hex_2b.Thm_GlobalTheory_LocalDensityCompare_q_smul
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_18.hex_a6.Thm_GlobalTheory_T_local_quadratic_density_near_one
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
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
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.GBall
variable {F : Type} [Field F] [NumberField F]
variable {v : HeightOneSpectrum (𝓞 F)} {ι : Type} [Fintype ι]
namespace GlobalTheory.CompanionTheory.SW.GBall
theorem _root_.solution {lam : Measure (Fv F v)} (hstd : IsStdV v lam) (h2 : Valued.v (2 : Fv F v) = 1)
    [DecidableEq ι] (B : Matrix ι ι (Fv F v)) (hsym : B.IsSymm)
    (hB : ∀ i j, B i j ∈ v.adicCompletionIntegers F) (hdet : Valued.v B.det = 1)
    (M : ℕ) (hc : Fintype.card ι = 2 * M) (hM : 3 ≤ M) (n : ℕ) :
    ∀ s : Fv F v, s ∈ v.adicCompletionIntegers F → s ≠ 0 → WithZero.exp (-(n : ℤ)) ≤ Valued.v s →
      ∃ D : ℝ≥0, |(D : ℝ) - 1| ≤ 2 / (Ideal.absNorm v.asIdeal : ℝ) ^ (M - 1) ∧
        ∀ A : Set (Fv F v), MeasurableSet A → A ⊆ {z | Valued.v (z - s) < Valued.v s} →
          (Measure.pi fun _ : ι => lam) {x | (∀ i, x i ∈ v.adicCompletionIntegers F) ∧
            (2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) ∈ A} = (D : ℝ≥0∞) * lam A := by
  haveI := borel_Fv (F := F) (v := v)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hs hs0 hsn
  obtain ⟨π, hπ⟩ := exists_unif v
  have hπ0 : π ≠ 0 := pi_ne_zero hπ
  have hN1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hN0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
  have hq2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
    have : 2 ≤ Ideal.absNorm v.asIdeal := by omega
    exact_mod_cast this
  obtain ⟨Dp, hDpb, hP⟩ := GlobalTheory.T.local_quadratic_density_near_one F v lam hstd h2 ι B hsym hB hdet M hc (by omega) s hs
  have hvs0 : Valued.v s ≠ 0 := (Valuation.ne_zero_iff _).mpr hs0
  have hL : Valued.v s = WithZero.exp (WithZero.log (Valued.v s)) := (WithZero.exp_log hvs0).symm
  have hLn : -(n : ℤ) ≤ WithZero.log (Valued.v s) := by
    have h := hsn
    rw [hL, WithZero.exp_le_exp] at h
    exact h
  have hvs1 : Valued.v s ≤ 1 := hs
  have hmeasPrim : MeasurableSet {x : ι → Fv F v | ∃ i, Valued.v (x i) = 1} := meas_prim
  have hinter : ∀ A : Set (Fv F v),
      {x : ι → Fv F v | (∀ i, x i ∈ v.adicCompletionIntegers F) ∧ (2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) ∈ A} ∩
        {x | ∃ i, Valued.v (x i) = 1} =
      {x | (∀ i, x i ∈ v.adicCompletionIntegers F) ∧ (∃ i, Valued.v (x i) = 1) ∧
        (2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) ∈ A} := by
    intro A
    ext x
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    tauto
  have hsplit : ∀ A : Set (Fv F v),
      (Measure.pi fun _ : ι => lam)
        {x : ι → Fv F v | (∀ i, x i ∈ v.adicCompletionIntegers F) ∧ (2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) ∈ A} =
      (Measure.pi fun _ : ι => lam)
        ({x : ι → Fv F v | (∀ i, x i ∈ v.adicCompletionIntegers F) ∧ (2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) ∈ A} ∩
          {x | ∃ i, Valued.v (x i) = 1}) +
      (Measure.pi fun _ : ι => lam)
        ({x : ι → Fv F v | (∀ i, x i ∈ v.adicCompletionIntegers F) ∧ (2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) ∈ A} \
          {x | ∃ i, Valued.v (x i) = 1}) :=
    fun A => (measure_inter_add_diff _ hmeasPrim).symm
  rcases le_or_gt (-1 : ℤ) (WithZero.log (Valued.v s)) with hbig | hsmall
  · refine ⟨Dp, ?_, fun A hA hA' => ?_⟩
    · have hpow : (Ideal.absNorm v.asIdeal : ℝ) ^ (M - 1) ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (2 * M - 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hpos : 0 < (Ideal.absNorm v.asIdeal : ℝ) ^ (M - 1) := by positivity
      have h1 : 1 / (Ideal.absNorm v.asIdeal : ℝ) ^ (2 * M - 1) ≤ 1 / (Ideal.absNorm v.asIdeal : ℝ) ^ (M - 1) :=
        one_div_le_one_div_of_le hpos hpow
      have h2' : 2 / (Ideal.absNorm v.asIdeal : ℝ) ^ (M - 1) =
          1 / (Ideal.absNorm v.asIdeal : ℝ) ^ (M - 1) + 1 / (Ideal.absNorm v.asIdeal : ℝ) ^ (M - 1) := by ring
      rw [h2']
      linarith
    · have hsub1 : A ⊆ {z | Valued.v (z - s) < 1} := fun z hz => lt_of_lt_of_le (hA' hz) hvs1
      have hempty : {x : ι → Fv F v | (∀ i, x i ∈ v.adicCompletionIntegers F) ∧
          (2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) ∈ A} \ {x | ∃ i, Valued.v (x i) = 1} = ∅ := by
        refine Set.subset_empty_iff.mp (fun x hx => ?_)
        obtain ⟨⟨hint, hQ⟩, hnp⟩ := hx
        have hle := q_nonprim h2 hB hπ hint hnp
        have heq : Valued.v ((2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x))) = Valued.v s :=
          Valuation.map_eq_of_sub_lt _ (hA' hQ)
        rw [heq, hL, WithZero.exp_le_exp] at hle
        exact absurd hle (by omega)
      rw [hsplit A, hempty, measure_empty, add_zero, hinter A, hP A hA hsub1]
  · obtain ⟨s', hss⟩ : ∃ s' : Fv F v, π * (π * s') = s :=
      ⟨π⁻¹ * (π⁻¹ * s), by rw [mul_inv_cancel_left₀ hπ0, mul_inv_cancel_left₀ hπ0]⟩
    have hrel : Valued.v s = WithZero.exp (-2 : ℤ) * Valued.v s' := by rw [← hss, val_pp hπ]
    have hvs'0 : Valued.v s' ≠ 0 := by
      intro h0
      apply hvs0
      rw [hrel, h0, mul_zero]
    have hL' : Valued.v s' = WithZero.exp (WithZero.log (Valued.v s')) := (WithZero.exp_log hvs'0).symm
    have hLL : WithZero.log (Valued.v s) = -2 + WithZero.log (Valued.v s') := by
      have h := hrel
      rw [hL, hL', ← WithZero.exp_add] at h
      have h1 := WithZero.exp_le_exp.mp h.le
      have h2'' := WithZero.exp_le_exp.mp h.ge
      omega
    have hs'int : s' ∈ v.adicCompletionIntegers F := by
      show Valued.v s' ≤ 1
      rw [hL']
      exact (WithZero.exp_le_exp.mpr (by omega : WithZero.log (Valued.v s') ≤ 0)).trans_eq WithZero.exp_zero
    have hs'0 : s' ≠ 0 := (Valuation.ne_zero_iff _).mp hvs'0
    have hn2 : 2 ≤ n := by omega
    have hs'n : WithZero.exp (-((n - 2 : ℕ) : ℤ)) ≤ Valued.v s' := by
      rw [hL', WithZero.exp_le_exp]
      omega
    obtain ⟨D', hD'b, hD'P⟩ := ih (n - 2) (by omega) s' hs'int hs'0 hs'n
    set K : ℝ≥0 := (Ideal.absNorm v.asIdeal : ℝ≥0) ^ (2 * M) with hK
    have hK0 : K ≠ 0 := pow_ne_zero _ (by exact_mod_cast hN0)
    set c : ℝ≥0 := (Ideal.absNorm v.asIdeal : ℝ≥0) ^ 2 / K with hc'
    have hcK : K * c = (Ideal.absNorm v.asIdeal : ℝ≥0) ^ 2 := by
      rw [hc', mul_div_assoc', mul_div_cancel_left₀ _ hK0]
    refine ⟨Dp + c * D', ?_, fun A hA hA' => ?_⟩
    · have hcast : ((Dp + c * D' : ℝ≥0) : ℝ) =
          (Dp : ℝ) + (Ideal.absNorm v.asIdeal : ℝ) ^ 2 / (Ideal.absNorm v.asIdeal : ℝ) ^ (2 * M) * (D' : ℝ) := by
        rw [hc', hK]
        push_cast
        ring
      rw [hcast]
      exact bound_step hq2 hM hD'b hDpb
    · have hsub1 : A ⊆ {z | Valued.v (z - s) < 1} := fun z hz => lt_of_lt_of_le (hA' hz) hvs1
      obtain ⟨hA'meas, hlamA'⟩ := lam_scale hstd hπ hA
      have hA'sub : {z | π * (π * z) ∈ A} ⊆ {z | Valued.v (z - s') < Valued.v s'} := by
        intro z hz
        have h := hA' hz
        simp only [Set.mem_setOf_eq] at h ⊢
        have he : π * (π * z) - s = π * (π * (z - s')) := by rw [← hss]; ring
        rw [he, val_pp hπ, hrel] at h
        by_contra hcon
        have := mul_le_mul_of_nonneg_left (not_lt.mp hcon) (zero_le : (0 : WithZero (Multiplicative ℤ)) ≤ WithZero.exp (-2 : ℤ))
        exact absurd h (not_lt.mpr this)
      have hD'A := hD'P _ hA'meas hA'sub
      have hset : {y : ι → Fv F v | (fun i => π * y i) ∈
          ({x : ι → Fv F v | (∀ i, x i ∈ v.adicCompletionIntegers F) ∧ (2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) ∈ A} \
            {x | ∃ i, Valued.v (x i) = 1})} =
          {y | (∀ i, y i ∈ v.adicCompletionIntegers F) ∧
            (2 : Fv F v)⁻¹ * (y ⬝ᵥ (B *ᵥ y)) ∈ {z | π * (π * z) ∈ A}} := by
        ext y
        simp only [Set.mem_setOf_eq, Set.mem_diff]
        constructor
        · rintro ⟨⟨hint, hQ⟩, hnp⟩
          refine ⟨fun i => ?_, ?_⟩
          · have h1 : Valued.v (π * y i) ≤ 1 := hint i
            have h2' : Valued.v (π * y i) ≠ 1 := fun h => hnp ⟨i, h⟩
            have h3 := div_int hπ h1 h2'
            rwa [← mul_assoc, inv_mul_cancel₀ hπ0, one_mul] at h3
          · rw [← q_smul]
            exact hQ
        · rintro ⟨hyint, hQ⟩
          refine ⟨⟨fun i => (pi_mul_lt hπ (hyint i)).le, ?_⟩, ?_⟩
          · rw [q_smul]
            exact hQ
          · rintro ⟨i, hi⟩
            exact absurd hi (pi_mul_lt hπ (hyint i)).ne
      have hscale := pi_scale hstd hπ
        ({x : ι → Fv F v | (∀ i, x i ∈ v.adicCompletionIntegers F) ∧ (2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) ∈ A} \
          {x | ∃ i, Valued.v (x i) = 1})
      rw [hset, hD'A, hlamA', hc] at hscale
      have hKe : (Ideal.absNorm v.asIdeal : ℝ≥0∞) ^ (2 * M) = (K : ℝ≥0∞) := by
        rw [hK]; push_cast; rfl
      rw [hKe] at hscale
      have hnp : (Measure.pi fun _ : ι => lam)
          ({x : ι → Fv F v | (∀ i, x i ∈ v.adicCompletionIntegers F) ∧ (2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) ∈ A} \
            {x | ∃ i, Valued.v (x i) = 1}) = ((c * D' : ℝ≥0) : ℝ≥0∞) * lam A := by
        apply (ENNReal.mul_right_inj (a := (K : ℝ≥0∞)) (by exact_mod_cast hK0) ENNReal.coe_ne_top).mp
        rw [← hscale, ← mul_assoc (K : ℝ≥0∞), ← ENNReal.coe_mul, ← mul_assoc K c D', hcK]
        push_cast
        ring
      rw [hsplit A, hnp, hinter A, hP A hA hsub1]
      push_cast
      ring
end GlobalTheory.CompanionTheory.SW.GBall
