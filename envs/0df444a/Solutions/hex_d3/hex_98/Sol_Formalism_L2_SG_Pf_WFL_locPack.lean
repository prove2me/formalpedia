-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.locPack
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:04:29.651356+00:00
-- url     : https://prove2.me/submissions/2f155fdb-4e84-4df8-a9ec-45350930530e

import Mathlib
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_70.hex_95.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselFrame
import Theorems.hex_ac.hex_26.Thm_Formalism_L2_SG_Pf_WFL_Qm_mul_Qi
import Theorems.hex_a7.hex_8c.Thm_Formalism_L2_SG_Pf_WFL_psiGen_UW_mul
import Theorems.hex_78.hex_8a.Thm_Formalism_L2_SG_Pf_WFL_psi_conj
import Theorems.hex_d5.hex_cc.Thm_Formalism_L2_SG_Pf_WFL_Qm_zB
import Theorems.hex_01.hex_45.Thm_Formalism_L2_SG_Pf_WFL_Tz_zB
import Theorems.hex_fc.hex_f5.Thm_Formalism_L2_SG_Pf_WFL_inWb_zB
import Theorems.hex_61.hex_36.Thm_Formalism_L2_SG_Pf_WFL_hcTypeW_piB
import Theorems.hex_92.hex_2c.Thm_Formalism_L2_SG_Pf_WFL_uMat_mul
import Theorems.hex_ee.hex_d9.Thm_Formalism_L2_SG_Pf_WFL_uMat_one
import Theorems.hex_8e.hex_78.Thm_Formalism_L2_SG_Pf_WFL_cM_closedEmb
import Theorems.hex_f4.hex_18.Thm_Formalism_L2_SG_Pf_WFL_cM_measEmb
import Theorems.hex_0d.hex_55.Thm_Formalism_L2_SG_Pf_WFL_CayPair_BP
import Theorems.hex_fe.hex_b5.Thm_Formalism_L2_SG_Pf_WFL_CayPair_PB
import Theorems.hex_68.hex_dd.Thm_Formalism_L2_SG_Pf_WFL_isHaarOn_G
import Theorems.hex_b6.hex_ae.Thm_Formalism_L2_SG_Pf_WFL_isHaarOn_S
import Theorems.hex_dc.hex_95.Thm_Formalism_L2_SG_Pf_WFL_isQuotMeas_B
import Theorems.hex_1c.hex_7d.Thm_Formalism_L2_SG_Pf_WFL_cX_mem_UH
import Theorems.hex_b7.hex_00.Thm_Formalism_L2_SG_Pf_WFL_nuLoc_le
import Theorems.hex_98.hex_b0.Thm_Formalism_L2_SG_Pf_WFL_fdegH_map
import Theorems.hex_05.hex_7a.Thm_Formalism_L2_SG_Pf_WFL_cMprod
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_da.hex_e4.Thm_Formalism_L2_SG_WuDecayPf_opn_nonneg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_04.hex_e9.Thm_Formalism_MainNotions_S_Inh_exists_isCayleyU_eps48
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
open Matrix MeasureTheory Formalism.L2.SG.HidaSetting Formalism.QuantumDeterminants
open scoped InnerProductSpace
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL
variable {k r : ℕ}
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
open Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecay
variable {ε : Fin (2 * r + k + 1) → Bool} {e f : Fin r → Fin (2 * r + k + 1) → ℂ}
  {wf : Fin k → Fin (2 * r + k + 1) → ℂ} {z0 : Fin (2 * r + k + 1) → ℂ}
namespace Formalism.L2.SG.Pf.WFL
theorem _root_.solution (hB : BesselNVGap) (hCW : CoefWeightedLoc) (hWl : WlocExists) (hε : ε = eps48 k r)
    (hk : 1 ≤ k) (hke : Even k) {T : ℝ} (hT : 0 < T) {gg : ℕ} (hg : 0 < gg)
    {u : Fin k → ℝ} {v : Fin (k - 1) → ℝ} {b : Fin (2 * r + 2) → ℝ} (hu : Formalism.QuantumDeterminants.IsHCParam u)
    (hl : Formalism.QuantumDeterminants.IsHCParam (lam48 k r v b)) (hI : InterlacingCondition k r u v b) (hH : HalfIntegralDifference k r u v b)
    (hGap : GapBig k r b) {z : Fin (2 * r + k + 1) → ℂ} (hz0 : z0 = z0v T z) (hF : IsFrameJ ε e f wf z0)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {σ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ → (H →L[ℂ] H)} (hDS : IsDS ε (lam48 k r v b) σ)
    {w : H} (hw : IsLowUnit ε (lam48 k r v b) σ w)
    {Vl : Type} [NormedAddCommGroup Vl] [InnerProductSpace ℂ Vl] [FiniteDimensional ℂ Vl]
    {πl : Matrix (Fin k) (Fin k) ℂ → (Vl →L[ℂ] Vl)} (hπ : IsHCTypeU k u πl)
    {μS ν : Measure (Formalism.REAL.UJ ε)} (hS : IsLocHaar (HNset ε e f wf z0 (zBv k r T)) μS) (hQ : IsLocQuot μS ν) :
    ∃ W : Formalism.REAL.UJ ε → Vl, Continuous W ∧
      (∀ s x : Formalism.REAL.UJ ε, ∀ h ∈ UWset k r (zBv k r T), ∀ m ∈ Nset k r,
        Qi ε e f wf z0 * uMat s * Qm e f wf z0 = h * m →
        W (s * x) = psiR ε gg e f z (uMat s) • piB ε e f wf z0 πl h (W x)) ∧
      (∀ x, Integrable (fun g => (((fdegOf (Formalism.REAL.muG ε) σ w : ℝ) : ℂ) * star ⟪w, σ (uMat g) w⟫_ℂ) •
          W (x * g)) (Formalism.REAL.muG ε) ∧
        ∫ g, (((fdegOf (Formalism.REAL.muG ε) σ w : ℝ) : ℂ) * star ⟪w, σ (uMat g) w⟫_ℂ) • W (x * g)
          ∂(Formalism.REAL.muG ε) = W x) ∧
      ∫⁻ x, ‖W x‖ₑ ∂ν < ⊤ ∧ ∫⁻ x, ‖W x‖ₑ ^ 2 ∂ν = 1 ∧
      ∫⁻ x, ‖W x‖ₑ * ENNReal.ofReal (nuLoc (e := e) (f := f) (wf := wf) (z0 := z0) (zBv k r T) x ^ N1H k r) ∂ν < ⊤ ∧
      ∃ (α : Formalism.REAL.UJ ε → ℂ) (Ω : Set (Formalism.REAL.UJ ε)) (a : ℝ), IsCompact Ω ∧ 1 ∈ Ω ∧
        Measurable α ∧ (∀ y, α y ≠ 0 → y ∈ Ω) ∧ (∀ y, ‖α y‖ ≤ a) ∧
        ∀ x, Integrable (fun g => α g • W (x * g)) (Formalism.REAL.muG ε) ∧
          ∫ g, α g • W (x * g) ∂(Formalism.REAL.muG ε) = W x := by
  obtain ⟨P0, hP0⟩ := Formalism.MainNotions.S.Inh.exists_isCayleyU_eps48 k r hk
  have hCP : CayPair ε P0 (Hpk k r * P0ᴴ * Formalism.REAL.Jm ε) := ⟨hε ▸ hP0.1.2, rfl⟩
  generalize hB0 : Hpk k r * P0ᴴ * Formalism.REAL.Jm ε = B0 at hCP
  have hinv : P0⁻¹ = B0 := Matrix.inv_eq_left_inv hCP.BP
  have hσB1 : (fun g => (fun M => σ (P0 * M * B0)) (P0⁻¹ * g * P0)) = σ := by
    funext g
    simp only [hinv]
    congr 1
    simp only [← Matrix.mul_assoc, hCP.PB, Matrix.one_mul]
    rw [Matrix.mul_assoc, hCP.PB, Matrix.mul_one]
  have hP0' : IsCayleyU k r ε P0 := hε ▸ hP0
  have hDSB : IsDSHpk k r (eps48 k r) (lam48 k r v b) (fun M => σ (P0 * M * B0)) :=
    hε ▸ ⟨P0, hP0', by rw [hσB1]; exact hDS⟩
  have hwB : IsLowUnitH k r (eps48 k r) (lam48 k r v b) (fun M => σ (P0 * M * B0)) w :=
    hε ▸ ⟨P0, hP0', by rw [hσB1]; exact hw⟩
  have hS48 : RealPlaceNumericalSetting k r (zBv k r T) (fun _ => ((4 * Real.pi / gg : ℝ) : ℂ)) u v b := by
    refine ⟨hk, hke, inWb_zB T, by rw [Tz_zB hT.le]; exact hT, fun _ => ?_, hu, hl, hI, hH, hGap⟩
    have : (0 : ℝ) < 4 * Real.pi / gg := by positivity
    show ((4 * Real.pi / gg : ℝ) : ℂ) ≠ 0
    exact_mod_cast this.ne'
  have hπB := hcTypeW_piB hF hT.le hπ
  have hG := isHaarOn_G hCP
  have hSB := isHaarOn_S hF hS
  have hQB := isQuotMeas_B hF hCP hQ
  obtain ⟨WB, hcont, hequiv, hrep, hL1, hL2, hwt, α, Ω, a, hΩc, h1Ω, hΩU, hαm, hαs, hαb, hαr⟩ :=
    hWl hB hCW k r (zBv k r T) _ u v b hS48 H _ hDSB Vl (piB ε e f wf z0 πl) hπB w hwB _ _ _ hG hSB hQB
  have embG := cM_measEmb (ε := ε) (A := B0) (B := P0) (A' := P0) (B' := B0) hCP.PB hCP.PB
  have embX := cM_measEmb (ε := ε) (A := Qi ε e f wf z0) (B := P0) (A' := Qm e f wf z0) (B' := B0)
    (Qm_mul_Qi hF) hCP.PB
  have hXU : ∀ x, Matrix.of (cM (Qi ε e f wf z0) P0 x) ∈ UH (Hpk k r) := cX_mem_UH hF hCP
  have hfd : fdegH ((Formalism.REAL.muG ε).map (cM B0 P0)) (fun M => σ (P0 * M * B0)) w = fdegOf (Formalism.REAL.muG ε) σ w :=
    fdegH_map hCP σ w
  have hσg : ∀ g : Formalism.REAL.UJ ε, σ (P0 * (Matrix.of (cM B0 P0 g) : Mat k r) * B0) = σ (uMat g) := by
    intro g
    show σ (P0 * (B0 * uMat g * P0) * B0) = σ (uMat g)
    congr 1; simp only [← Matrix.mul_assoc, hCP.PB, Matrix.one_mul]; rw [Matrix.mul_assoc, hCP.PB, Matrix.mul_one]
  refine ⟨fun x => WB (cM (Qi ε e f wf z0) P0 x), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcont.comp_continuous (cM_closedEmb (Qm_mul_Qi hF) hCP.PB).continuous hXU
  · intro s x h hh m hm hsm
    have h1 : Matrix.of (cM (Qi ε e f wf z0) P0 (s * x)) = h * m * Matrix.of (cM (Qi ε e f wf z0) P0 x) := by
      rw [← hsm]
      show Qi ε e f wf z0 * uMat (s * x) * P0 = Qi ε e f wf z0 * uMat s * Qm e f wf z0 * (Qi ε e f wf z0 * uMat x * P0)
      rw [uMat_mul]; simp only [← Matrix.mul_assoc]; rw [Matrix.mul_assoc _ (Qm e f wf z0), Qm_mul_Qi hF, Matrix.mul_one]
    have hz : Qm e f wf z0 *ᵥ zBv k r T = z := hz0 ▸ Qm_zB hT z
    show WB (Matrix.of (cM (Qi ε e f wf z0) P0 (s * x))) = _
    rw [h1, hequiv h hh m hm _ (hXU x), ← psiGen_UW_mul _ hh, ← hsm, psi_conj hF hz hg]
    rfl
  · intro x
    obtain ⟨hint, hval⟩ := hrep _ (hXU x)
    have hint2 := embG.integrable_map_iff.mp hint
    have hpt : ∀ g : Formalism.REAL.UJ ε, ((fun g' : Mt k r => eFun ((Formalism.REAL.muG ε).map (cM B0 P0))
        (fun M => σ (P0 * M * B0)) w (Matrix.of g') •
        WB (@HMul.hMul (Mat k r) (Mat k r) (Mat k r) _ (cM (Qi ε e f wf z0) P0 x) (Matrix.of g'))) ∘ cM B0 P0) g =
        (((fdegOf (Formalism.REAL.muG ε) σ w : ℝ) : ℂ) * star ⟪w, σ (uMat g) w⟫_ℂ) •
          WB (cM (Qi ε e f wf z0) P0 (x * g)) := by
      intro g
      simp only [Function.comp_apply, eFun]
      rw [hfd, hσg, cMprod hCP]
      rfl
    refine ⟨hint2.congr (ae_of_all _ hpt), ?_⟩
    rw [← integral_congr_ae (ae_of_all _ hpt)]
    exact (embG.integral_map _).symm.trans hval
  · refine lt_of_eq_of_lt ?_ hL1
    exact (embX.lintegral_map (μ := ν) (fun y : Mt k r => ‖WB (Matrix.of y)‖ₑ)).symm
  · refine Eq.trans ?_ hL2
    unfold l2SG
    rw [embX.lintegral_map]
    simp only [enorm_eq_nnnorm]
    rfl
  · have hc : 0 ≤ opn (Qm e f wf z0) * opn B0 :=
      mul_nonneg (Formalism.L2.SG.WuDecayPf.opn_nonneg _) (Formalism.L2.SG.WuDecayPf.opn_nonneg _)
    have hN : 0 ≤ N1H k r := by unfold N1H; positivity
    have hpt : ∀ x : Formalism.REAL.UJ ε, ‖WB (cM (Qi ε e f wf z0) P0 x)‖ₑ *
        ENNReal.ofReal (nuLoc (e := e) (f := f) (wf := wf) (z0 := z0) (zBv k r T) x ^ N1H k r) ≤
        ENNReal.ofReal ((opn (Qm e f wf z0) * opn B0) ^ N1H k r) * (‖WB (cM (Qi ε e f wf z0) P0 x)‖ₑ *
          ENNReal.ofReal (nuH k r (zBv k r T) (cM (Qi ε e f wf z0) P0 x) ^ N1H k r)) := by
      intro x
      have h0 : 0 ≤ nuLoc (e := e) (f := f) (wf := wf) (z0 := z0) (zBv k r T) x :=
        Real.iInf_nonneg fun _ => Formalism.L2.SG.WuDecayPf.opn_nonneg _
      have h0' : 0 ≤ nuH k r (zBv k r T) (cM (Qi ε e f wf z0) P0 x) :=
        Real.iInf_nonneg fun _ => Formalism.L2.SG.WuDecayPf.opn_nonneg _
      have hle := nuLoc_le hF hCP (zBv k r T) x
      rw [mul_left_comm]
      refine mul_le_mul' le_rfl ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hc _), ← Real.mul_rpow hc h0']
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow h0 hle hN)
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_eq_of_lt ?_ hwt)
    exact (embX.lintegral_map (μ := ν) (fun y : Mt k r =>
      ‖WB (Matrix.of y)‖ₑ * ENNReal.ofReal (nuH k r (zBv k r T) (Matrix.of y) ^ N1H k r))).symm
  · refine ⟨fun g => α (cM B0 P0 g), cM B0 P0 ⁻¹' Ω, a, (cM_closedEmb hCP.PB hCP.PB).isCompact_preimage hΩc, ?_,
      hαm.comp embG.measurable, fun y hy => hαs _ hy, fun y => hαb _, ?_⟩
    · show Matrix.of (cM B0 P0 (1 : Formalism.REAL.UJ ε)) ∈ Ω
      have : Matrix.of (cM B0 P0 (1 : Formalism.REAL.UJ ε)) = (1 : Mat k r) := by
        show B0 * uMat 1 * P0 = 1; rw [uMat_one, Matrix.mul_one, hCP.BP]
      rw [this]; exact h1Ω
    · intro x
      obtain ⟨hint, hval⟩ := hαr _ (hXU x)
      have hint2 := embG.integrable_map_iff.mp hint
      have hpt : ∀ g : Formalism.REAL.UJ ε, ((fun g' : Mt k r => α (Matrix.of g') •
          WB (@HMul.hMul (Mat k r) (Mat k r) (Mat k r) _ (cM (Qi ε e f wf z0) P0 x) (Matrix.of g'))) ∘ cM B0 P0) g =
          α (cM B0 P0 g) • WB (cM (Qi ε e f wf z0) P0 (x * g)) := by
        intro g
        simp only [Function.comp_apply]
        rw [cMprod hCP]
        rfl
      refine ⟨hint2.congr (ae_of_all _ hpt), ?_⟩
      rw [← integral_congr_ae (ae_of_all _ hpt)]
      exact (embG.integral_map _).symm.trans hval
end Formalism.L2.SG.Pf.WFL
