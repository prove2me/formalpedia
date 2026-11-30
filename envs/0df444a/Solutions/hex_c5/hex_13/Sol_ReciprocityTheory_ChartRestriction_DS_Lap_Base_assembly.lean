-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.assembly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:01:49.813917+00:00
-- url     : https://prove2.me/submissions/ae660bdd-7faa-4dda-8515-d0086b10e52b

import Definitions.hex_5d.hex_ce.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_AssemblyStatement
import Definitions.hex_f8.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_UnipotentExpHaarSqrtBound
import Definitions.hex_68.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PhiDecayCore
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_15.hex_b5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_HWExists
import Definitions.hex_53.hex_8a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_Assembly
import Theorems.hex_c1.hex_19.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Asm_cay_mem
import Theorems.hex_8d.hex_6c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Asm_cay_inG
import Theorems.hex_9a.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Asm_conj_sum_sub
import Theorems.hex_82.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Asm_re_sum_sub
import Theorems.hex_0a.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Asm_hs_nonneg
import Theorems.hex_c8.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Asm_hs_unreal
import Theorems.hex_ed.hex_0a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Asm_eight_n_q0_lt_needed_gap
import Theorems.hex_b4.hex_ee.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Asm_stdGap_of
import Theorems.hex_4d.hex_04.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Asm_norm_inner_w
import Theorems.hex_e0.hex_a7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Asm_unreal_continuous
import Theorems.hex_df.hex_11.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Asm_exp_unreal_continuous
import Theorems.hex_d7.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Asm_chart_embedding
import Theorems.hex_82.hex_3e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Asm_conjL_apply
import Theorems.hex_b1.hex_65.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Asm_bracketB_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3d.hex_e0.Thm_ReciprocityTheory_ChartRestriction_DS_HW_highest_weight_exists
import Theorems.hex_2b.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kType_exists
import Theorems.hex_22.hex_0e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_IsShear_comp
import Theorems.hex_78.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_S7_polar_exists
import Theorems.hex_71.hex_7d.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_dec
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open Finset Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS
open Asm
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
theorem _root_.solution : AssemblyStatement := by
  intro hB1 hB3 hB4 hB5 hB6 hB7a hB7b hLamT hPsi hLink
  intro k r u v b hk hHC hIl hH
  obtain ⟨huHC, hq0, hlin, hWwt, t₁, ht₁⟩ := hLamT k r u v b hk hHC hIl hH
  obtain ⟨P, hP, hPW, htr, hpsi⟩ := hB1 k r hk
  obtain ⟨hinj, -, hunr, hNhaar, -⟩ := hB4 k r
  obtain ⟨c5, hc5, hmaj⟩ := hB5 k r (parEps k r) P hP
  obtain ⟨μW, hμW, hμW1⟩ := hB7a k r
  obtain ⟨Hπ, iπ1, iπ2, π', hπ'⟩ := HW.highest_weight_exists k u huHC
  have hT : ∀ t : ℕ, t₁ ≤ t →
      Nonempty (S7.KType (parEps k r) (lowK (parEps k r) (lamT k r u b t))) :=
    fun t ht => HW.kType_exists _ _ (ht₁ t ht).1
  have hMu : ∀ t : ℕ, t₁ ≤ t → ∃ μ : Fin (2 * r + k + 1) → ℤ, S7.IsMu (lamT k r u b t) μ := by
    intro t ht
    choose m hm using (ht₁ t ht).1.2
    refine ⟨fun a => m a + (((2 * r + k + 1 : ℕ) : ℤ) - 1 - ((a : ℕ) : ℤ)), fun a => ?_⟩
    have h1 := hm a
    simp only [rho]
    push_cast at h1 ⊢
    linarith
  choose μ hμ using hMu

  have hGap : ∀ t (ht : t₁ ≤ t), GapAtLeast (parEps k r) (lamT k r u b t) ((t : ℝ) / 2) :=
    fun t ht => (ht₁ t ht).2.2.1
  have h8 : ∀ t (ht : t₁ ≤ t), 8 * ((2 * r + k + 1 : ℕ) : ℝ) * (S7.q0 (parEps k r) : ℝ) < (t : ℝ) / 2 :=
    fun t ht => (eight_n_q0_lt_needed_gap _).trans (ht₁ t ht).2.2.2
  have hPF : ∀ t (ht : t₁ ≤ t), IsPsiFor (parEps k r) (lamT k r u b t) (Classical.choice (hT t ht))
      (S7.PsiM (Classical.choice (hT t ht)) (μ t ht)) ∧
      ContinuousOn (S7.PsiM (Classical.choice (hT t ht)) (μ t ht)) (UJset (parEps k r)) :=
    fun t ht => hPsi _ _ _ _ _ _ (ht₁ t ht).1 (hμ t ht) (hGap t ht) hq0 (h8 t ht)

  have hU : ∀ x : Formalism.MainNotions.S.lieE (Formalism.QuantumDeterminants.Nset k r),
      Formalism.MainNotions.S.unrealify (x : EuclideanSpace ℝ _) ∈ Formalism.MainNotions.S.lieOf (Formalism.QuantumDeterminants.Nset k r) := hunr
  have hexpN : ∀ x : Formalism.MainNotions.S.lieE (Formalism.QuantumDeterminants.Nset k r),
      NormedSpace.exp (Formalism.MainNotions.S.unrealify (x : EuclideanSpace ℝ _)) ∈ Formalism.QuantumDeterminants.Nset k r := by
    intro x; simpa using hU x 1
  have hgU : ∀ x : Formalism.MainNotions.S.lieE (Formalism.QuantumDeterminants.Nset k r),
      P * NormedSpace.exp (Formalism.MainNotions.S.unrealify (x : EuclideanSpace ℝ _)) * P⁻¹ ∈ UJset (parEps k r) :=
    fun x => cay_mem hP (hexpN x).1
  have hτre : ∀ x : Formalism.MainNotions.S.lieE (Formalism.QuantumDeterminants.Nset k r),
      (trace (dMat (dNode k r) * conjL P x)).re = 0 := by
    intro x; rw [conjL_apply, htr _ (hU x)]; exact re_sum_sub _ _
  have hτconj : ∀ x : Formalism.MainNotions.S.lieE (Formalism.QuantumDeterminants.Nset k r),
      starRingEnd ℂ (trace (dMat (dNode k r) * conjL P x)) = -trace (dMat (dNode k r) * conjL P x) := by
    intro x; rw [conjL_apply, htr _ (hU x)]; exact conj_sum_sub _ _
  have hτc : Continuous fun x : Formalism.MainNotions.S.lieE (Formalism.QuantumDeterminants.Nset k r) => trace (dMat (dNode k r) * conjL P x) :=
    (continuous_const.matrix_mul ((continuous_const.matrix_mul unreal_continuous).matrix_mul
      continuous_const)).matrix_trace

  let f : ℕ → Formalism.MainNotions.S.lieE (Formalism.QuantumDeterminants.Nset k r) → ℂ := fun t x =>
    if ht : t₁ ≤ t then
      ⟪(Classical.choice (hT t ht)).w, S7.PsiM (Classical.choice (hT t ht)) (μ t ht)
          (P * NormedSpace.exp (Formalism.MainNotions.S.unrealify (x : EuclideanSpace ℝ _)) * P⁻¹)
          (Classical.choice (hT t ht)).w⟫_ℂ *
        Complex.exp (-((t : ℂ) * trace (dMat (dNode k r) * conjL P x)))
    else 0
  have hfe : ∀ t (ht : t₁ ≤ t) x, f t x =
      ⟪(Classical.choice (hT t ht)).w, S7.PsiM (Classical.choice (hT t ht)) (μ t ht)
          (P * NormedSpace.exp (Formalism.MainNotions.S.unrealify (x : EuclideanSpace ℝ _)) * P⁻¹)
          (Classical.choice (hT t ht)).w⟫_ℂ *
        Complex.exp (-((t : ℂ) * trace (dMat (dNode k r) * conjL P x))) :=
    fun t ht x => dif_pos ht
  have hgc : Continuous fun x : Formalism.MainNotions.S.lieE (Formalism.QuantumDeterminants.Nset k r) =>
      P * NormedSpace.exp (Formalism.MainNotions.S.unrealify (x : EuclideanSpace ℝ _)) * P⁻¹ :=
    (continuous_const.matrix_mul exp_unreal_continuous).matrix_mul continuous_const
  have hPc : ∀ t (ht : t₁ ≤ t), Continuous fun x : Formalism.MainNotions.S.lieE (Formalism.QuantumDeterminants.Nset k r) =>
      S7.PsiM (Classical.choice (hT t ht)) (μ t ht)
        (P * NormedSpace.exp (Formalism.MainNotions.S.unrealify (x : EuclideanSpace ℝ _)) * P⁻¹) :=
    fun t ht => (hPF t ht).2.comp_continuous hgc hgU
  have hfc : ∀ t (ht : t₁ ≤ t), Continuous (f t) := by
    intro t ht
    have : f t = fun x => _ := funext (hfe t ht)
    rw [this]
    exact (continuous_const.inner ((hPc t ht).clm_apply continuous_const)).mul
      (Complex.continuous_exp.comp (continuous_const.mul hτc).neg)

  have hbound : ∀ t (ht : t₁ ≤ t) (x : Formalism.MainNotions.S.lieE (Formalism.QuantumDeterminants.Nset k r)),
      ‖S7.PsiM (Classical.choice (hT t ht)) (μ t ht)
          (P * NormedSpace.exp (Formalism.MainNotions.S.unrealify (x : EuclideanSpace ℝ _)) * P⁻¹)‖ ≤
        (1 + ‖x‖ ^ 2) ^ (-(c5 / 16 * (t : ℝ))) := by
    intro t ht x
    obtain ⟨κ, X, hX, hkX⟩ := S7.polar_exists (hgU x)
    have hdec := S7.psiM_dec (Classical.choice (hT t ht)) (μ t ht) (hμ t ht) (ht₁ t ht).1 (hGap t ht)
      hq0 κ hX
    have hm := hmaj _ (hU x) κ X hX hkX
    rw [hs_unreal] at hm
    have hxn : ‖(x : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool))‖ = ‖x‖ := rfl
    rw [hxn] at hm
    rw [hkX]
    refine hdec.trans ?_
    have h1p : 0 < 1 + ‖x‖ ^ 2 := by positivity
    rw [Real.rpow_def_of_pos h1p]
    apply Real.exp_le_exp.mpr
    have h2 := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ (t : ℝ) / 16 by positivity)
    nlinarith [h2]
  have hbd : ∀ᶠ t : ℕ in atTop, ∀ x, ‖f t x‖ ≤ (1 + 1 * ‖x‖ ^ 2) ^ (-(c5 / 16 * (t : ℝ))) := by
    filter_upwards [eventually_ge_atTop t₁] with t ht x
    rw [hfe t ht x, one_mul, norm_mul, Complex.norm_exp]
    have hre : (-((t : ℂ) * trace (dMat (dNode k r) * conjL P x))).re = 0 := by
      simp [Complex.mul_re, hτre x]
    rw [hre, Real.exp_zero, mul_one]
    exact (norm_inner_w _ _).trans (hbound t ht x)

  let B := (bracketB (parEps k r) (dNode k r)).compl₁₂ (conjL P) (conjL P)
  have hBx : ∀ x, B x x = qForm (parEps k r) (dNode k r) (conjL P x) / 2 :=
    fun x => bracketB_apply _ _ _
  have hlim : ∀ x, Tendsto (fun t : ℕ => f t ((Real.sqrt t)⁻¹ • x)) atTop
      (𝓝 (Complex.exp (-(B x x)))) := by
    intro x
    obtain ⟨C, hC⟩ := hB3 (2 * r + k + 1) (parEps k r) (dNode k r) (lowK (parEps k r) (lamT k r u b 0))
      (Real.sqrt (S7.hs (conjL P x)))
    have hlimC : Tendsto (fun t : ℕ => C / Real.sqrt t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlimC
    filter_upwards [eventually_ge_atTop t₁, eventually_ge_atTop 1] with t ht ht1
    have ht1' : (1 : ℝ) ≤ t := by exact_mod_cast ht1
    obtain ⟨H, i1, i2, σ, w, hsm, hcoef⟩ := hLink _ _ _ (Classical.choice (hT t ht))
      (S7.PsiM (Classical.choice (hT t ht)) (μ t ht)) (stdGap_of (ht₁ t ht).2) (hPF t ht).1
    have hY := cay_inG hP (hU x)
    have hB3' := hC t ht1' H σ _ w hsm (hlin t) (conjL P x) hY (Real.sq_sqrt (hs_nonneg _)).symm.le
    have hus : Formalism.MainNotions.S.unrealify
        ((((Real.sqrt t)⁻¹ • x : Formalism.MainNotions.S.lieE (Formalism.QuantumDeterminants.Nset k r))) : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool)) =
        ((((Real.sqrt t)⁻¹ : ℝ) : ℂ)) • Formalism.MainNotions.S.unrealify (x : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool)) := by
      rw [Submodule.coe_smul, Complex.coe_smul]
      exact (unrealL (2 * r + k + 1)).map_smul _ _
    have hcj : P * NormedSpace.exp ((((Real.sqrt t)⁻¹ : ℝ) : ℂ) • Formalism.MainNotions.S.unrealify (x : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool))) *
        P⁻¹ = NormedSpace.exp ((((Real.sqrt t)⁻¹ : ℝ) : ℂ) • conjL P x) := by
      rw [← Matrix.exp_conj _ _ hP.1, conjL_apply, Matrix.mul_smul, Matrix.smul_mul]
    have hmem : NormedSpace.exp ((((Real.sqrt t)⁻¹ : ℝ) : ℂ) • conjL P x) ∈ UJset (parEps k r) := by
      rw [← hcj]; exact cay_mem hP (hU x _).1
    have hτs : trace (dMat (dNode k r) * conjL P ((Real.sqrt t)⁻¹ • x)) =
        (((Real.sqrt t)⁻¹ : ℝ) : ℂ) * trace (dMat (dNode k r) * conjL P x) := by
      rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul]
    have hts : (t : ℂ) * (((Real.sqrt t)⁻¹ : ℝ) : ℂ) = ((Real.sqrt t : ℝ) : ℂ) := by
      have h := Real.div_sqrt (x := (t : ℝ))
      rw [div_eq_mul_inv] at h
      exact_mod_cast h
    have hfx : f t ((Real.sqrt t)⁻¹ • x) =
        ⟪w, σ (NormedSpace.exp ((((Real.sqrt t)⁻¹ : ℝ) : ℂ) • conjL P x)) w⟫_ℂ *
          Complex.exp (-((Real.sqrt t : ℂ) * trace (dMat (dNode k r) * conjL P x))) := by
      rw [hfe t ht, hus, hcj, ← hcoef _ hmem, hτs, ← mul_assoc, hts]
    rw [hfx, hBx, show -(qForm (parEps k r) (dNode k r) (conjL P x) / 2) =
      -qForm (parEps k r) (dNode k r) (conjL P x) / 2 by ring]
    exact hB3'

  have hm : ∀ᶠ t : ℕ in atTop, AEStronglyMeasurable (f t) volume := by
    filter_upwards [eventually_ge_atTop t₁] with t ht
    exact (hfc t ht).aestronglyMeasurable
  have hγ : 0 < c5 / 16 := by positivity
  have hev := hB6 (Formalism.MainNotions.S.lieE (Formalism.QuantumDeterminants.Nset k r)) volume f hm B hlim one_pos hγ hbd
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt
    ((Module.finrank ℝ (Formalism.MainNotions.S.lieE (Formalism.QuantumDeterminants.Nset k r)) : ℝ) / (2 * (c5 / 16)))
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp (hev.and (eventually_ge_atTop (max (max t₁ N₂) 1)))
  refine ⟨t₀, fun t ht => ?_⟩
  obtain ⟨⟨-, hne⟩, htm⟩ := ht₀ t ht
  have htt : t₁ ≤ t := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) htm)
  have htN : N₂ ≤ t := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) htm)
  have ht1 : 1 ≤ t := le_trans (le_max_right _ _) htm

  haveI : Nontrivial Hπ := hπ'.1
  haveI hFD : FiniteDimensional ℂ Hπ := hπ'.2.1
  haveI hCS : CompleteSpace Hπ := FiniteDimensional.complete ℂ Hπ
  let πm : Mat k r → (Hπ →L[ℂ] Hπ) := fun g =>
    π' (Matrix.of fun i j : Fin k => g (Formalism.QuantumDeterminants.wI k r i.castSucc) (Formalism.QuantumDeterminants.wI k r j.castSucc))
  have hblk : ∀ h : Matrix (Fin k) (Fin k) ℂ, πm (Formalism.MainNotions.S.blockW k r h) = π' h := by
    intro h
    show π' _ = π' h
    congr 1
    ext i j
    simp [Formalism.MainNotions.S.blockW, Formalism.QuantumDeterminants.wI]
  have hπb : (fun h => πm (Formalism.MainNotions.S.blockW k r h)) = π' := funext hblk
  have hHCU : Formalism.MainNotions.S.IsHCTypeU k u (fun h => πm (Formalism.MainNotions.S.blockW k r h)) := by rw [hπb]; exact hπ'
  obtain ⟨v0, -, hv0, hwt⟩ := hπ'.2.2.2.2.2.2.1
  let ξ : Hπ := ((‖v0‖⁻¹ : ℝ) : ℂ) • v0
  have hξn : ‖ξ‖ = 1 := by
    simp only [ξ]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  have hξw : Formalism.MainNotions.S.IsWtOn (Formalism.MainNotions.S.UJset (Formalism.MainNotions.S.allPos k)) (fun h => πm (Formalism.MainNotions.S.blockW k r h))
      (Formalism.QuantumDeterminants.lowK (Formalism.MainNotions.S.allPos k) u) ξ := by
    rw [hπb]
    intro θ _
    have hθK : Matrix.diagonal (fun a => Complex.exp ((θ a : ℂ) * Complex.I)) ∈
        Formalism.REAL.Kset (Formalism.MainNotions.S.allPos k) := by
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
          Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        congr 1
        funext a
        rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.norm_exp_ofReal_mul_I]
        simp
      · simp only [Formalism.REAL.Jm, Matrix.diagonal_mul_diagonal]
        congr 1
        funext a
        ring
    simp only [ξ]
    rw [ContinuousLinearMap.map_smul, hwt θ hθK, smul_comm]

  have hinWb : Formalism.QuantumDeterminants.inWb k r (z0 k r) := by
    intro i hi
    show (Pi.single (Formalism.QuantumDeterminants.wI k r (Fin.last k)) (1 : ℂ) : Fin (2 * r + k + 1) → ℂ) i = 0
    rw [Pi.single_apply, if_neg]
    intro hh
    subst hh
    simp only [Formalism.QuantumDeterminants.wI, Fin.val_last] at hi
    omega
  have key : ∀ (H : Mat k r) (i : Fin (2 * r + k + 1)),
      Formalism.QuantumDeterminants.herm H (Formalism.QuantumDeterminants.bvec i) (Formalism.QuantumDeterminants.bvec i) = H i i := by
    intro H i
    rw [show Formalism.QuantumDeterminants.herm H (Formalism.QuantumDeterminants.bvec i) (Formalism.QuantumDeterminants.bvec i) =
      ∑ j, star (Formalism.QuantumDeterminants.bvec i j) * (H *ᵥ Formalism.QuantumDeterminants.bvec i) j from rfl]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Formalism.QuantumDeterminants.bvec, Pi.single_apply, hj]) (by simp)]
    simp [Formalism.QuantumDeterminants.bvec, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hTz1 : Formalism.QuantumDeterminants.Tz k r (z0 k r) = 1 := by
    rw [Formalism.QuantumDeterminants.Tz, z0, key]
    simp [Formalism.QuantumDeterminants.Hpk, Formalism.QuantumDeterminants.wI]
  have hone : (1 : Mat k r) ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r) := by
    show (1 : Mat k r)ᴴ * Formalism.QuantumDeterminants.Hpk k r * 1 = Formalism.QuantumDeterminants.Hpk k r
    simp
  have hframe : Formalism.MainNotions.S.IsFrameW k r (z0 k r) 1 := by
    refine ⟨hone, fun a => ⟨Matrix.one_mulVec _, Matrix.one_mulVec _⟩, ?_⟩
    rw [Matrix.one_mulVec, hTz1, Real.sqrt_one]
    simp [z0]
  have hHCW : Formalism.MainNotions.S.IsHCTypeW k r (z0 k r) u πm := by
    refine ⟨1, hframe, ?_⟩
    have : (fun h => πm (1 * Formalism.MainNotions.S.blockW k r h * 1⁻¹)) = fun h => πm (Formalism.MainNotions.S.blockW k r h) := by
      funext h; rw [inv_one, Matrix.mul_one, Matrix.one_mul]
    rw [this]; exact hHCU
  have hcne : ∀ a, cBase r (t : ℝ) a ≠ 0 := by
    intro a
    have : (t : ℂ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
    simp [cBase, Complex.I_ne_zero, this]

  have hemb := chart_embedding hinj hU
  have hμN : Formalism.MainNotions.S.haarLie (Formalism.QuantumDeterminants.Nset k r) 1 = Measure.map (chart k r) volume := by
    rw [Formalism.MainNotions.S.haarLie, one_smul]; rfl
  have hI : ∫ m, psiCoef (Classical.choice (hT t htt)) (μ t htt) P (Classical.choice (hT t htt)).w
        (Classical.choice (hT t htt)).w (Matrix.of m) *
        starRingEnd ℂ (Formalism.MainNotions.S.psiGen k r (z0 k r) (cBase r t) (Matrix.of m))
        ∂(Formalism.MainNotions.S.haarLie (Formalism.QuantumDeterminants.Nset k r) 1) = ∫ x, f t x := by
    rw [hμN, hemb.integral_map]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    rw [hfe t htt x]
    show ⟪(Classical.choice (hT t htt)).w, S7.PsiM (Classical.choice (hT t htt)) (μ t htt)
        (P * NormedSpace.exp (Formalism.MainNotions.S.unrealify (x : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool))) * P⁻¹)
        (Classical.choice (hT t htt)).w⟫_ℂ *
        starRingEnd ℂ (Formalism.MainNotions.S.psiGen k r (z0 k r) (cBase r t)
          (NormedSpace.exp (Formalism.MainNotions.S.unrealify (x : EuclideanSpace ℝ (Fin (2 * r + k + 1) × Fin (2 * r + k + 1) × Bool))))) = _
    congr 1
    rw [hpsi _ (hU x) (t : ℝ), ← Complex.exp_conj, map_mul, Complex.conj_ofReal, ← conjL_apply, hτconj x]
    congr 1
    push_cast
    ring
  have hint2 : Integrable (fun m : Formalism.QuantumDeterminants.Mt k r =>
      ‖S7.PsiM (Classical.choice (hT t htt)) (μ t htt) (P * Matrix.of m * P⁻¹)‖)
      (Formalism.MainNotions.S.haarLie (Formalism.QuantumDeterminants.Nset k r) 1) := by
    rw [hμN, hemb.integrable_map_iff]
    have hfr : (Module.finrank ℝ (Formalism.MainNotions.S.lieE (Formalism.QuantumDeterminants.Nset k r)) : ℝ) < 2 * (c5 / 16) * t := by
      have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (c5 / 16))).mp hN₂
      have h2 : (N₂ : ℝ) ≤ t := by exact_mod_cast htN
      nlinarith
    refine Integrable.mono' (integrable_rpow_neg_one_add_norm_sq (μ := volume) hfr)
      ((hPc t htt).norm.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
    rw [Function.comp_apply, norm_norm]
    exact (hbound t htt x).trans (le_of_eq (by congr 1; ring))
  have h7 := hB7b k r (parEps k r) (lowK (parEps k r) (lamT k r u b t)) (Classical.choice (hT t htt))
    (μ t htt) P u (cBase r t) Hπ πm ξ μW (Formalism.MainNotions.S.haarLie (Formalism.QuantumDeterminants.Nset k r) 1) hk hP hPW hHCU hξn
    hξw (hWwt t) hμW hμW1 hNhaar.1 (hPF t htt).2 hint2
  refine ⟨Classical.choice (hT t htt), μ t htt, P, z0 k r, cBase r t, Hπ, iπ1, iπ2, hCS, πm, μW,
    Formalism.MainNotions.S.haarLie (Formalism.QuantumDeterminants.Nset k r) 1, hμ t htt, hP,
    ⟨hinWb, by rw [hTz1]; norm_num, hcne, hHCW, hμW, hNhaar⟩,
    (Classical.choice (hT t htt)).w, (Classical.choice (hT t htt)).w, ξ, 1, 1, hone, hone, ?_⟩
  intro h0
  rw [h0, inner_zero_right, hI] at h7
  have hfr : (Module.finrank ℂ Hπ : ℂ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℂ) (M := Hπ)).ne'
  rcases mul_eq_zero.mp h7.symm with h | h
  · exact inv_ne_zero hfr h
  · exact hne h
end ReciprocityTheory.ChartRestriction.DS.Lap.Base
