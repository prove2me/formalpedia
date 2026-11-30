-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_abs_sub_le_75882a90db7c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:35:24.195998+00:00
-- url     : https://prove2.me/submissions/d5d717fa-a2da-4165-916a-07035164a7db

import Mathlib
import Definitions.hex_7c.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRealGramComparison
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionSup
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_44.hex_1d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStB
import Definitions.hex_74.hex_93.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_BergmanDerivSt
import Definitions.hex_e7.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRealGramComparison
import Theorems.hex_dc.hex_92.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_resCGram_eq_711e4c69f012
import Theorems.hex_3f.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_integrable_dV_bb6ab1f009e6
import Theorems.hex_b7.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_quad_bGram_ea4c22357940
import Theorems.hex_ae.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_re_det_le_of_quad_ce050992b3b7
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_9e.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_conjPt_mem_pts_170b56317785
import Theorems.hex_15.hex_23.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuous_degZero_conj_resPt_80a7899a445f
import Theorems.hex_c4.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuous_degZero_resPt_584ad6e85ad5
import Theorems.hex_ef.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_integrable_gram_d87153b07a74
import Theorems.hex_b6.hex_99.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_integral_symMeasure_c44f516c8d92
import Theorems.hex_55.hex_77.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_posDef_gram_14724f82f339
import Theorems.hex_a9.hex_26.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_resChi_eq_9af96dfc6e13
import Theorems.hex_4e.hex_54.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_resPt_mem_pts_b99301076792
import Theorems.hex_07.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_MCDet_re_det_pos_df6c7fe9c329
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
import Theorems.hex_24.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_IsSecBasis_card_eq
import Theorems.hex_3a.hex_1f.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_continuousOn_normSq
import Theorems.hex_c6.hex_aa.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isDegZero_normSq
import Theorems.hex_6d.hex_46.Thm_ReciprocityTheory_GeometryOfNumbersTheory_bGram_isHermitian
import Theorems.hex_15.hex_f8.Thm_ReciprocityTheory_GeometryOfNumbersTheory_dot_bGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.RealGramComparison
open MvPolynomial MeasureTheory Filter Asymptotics Module ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder ComplexConjugate Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.RealGramComparison
theorem _root_.solution (hR : ResolutionSupBound.Statement) (d : HSMDatum D Ω κ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
      |resChi d n - resCChi d n| ≤
        (finrank ℤ (sec ℤ d.x n) : ℝ) * (Real.log 2 + Real.log K + D * Real.log n) := by
  classical
  obtain ⟨C, hC⟩ := hR D Ω κ d
  refine ⟨max (C ^ 2) 1, le_max_right _ _, fun n hn => ?_⟩
  set K := max (C ^ 2) 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogK := Real.log_nonneg hK1
  have hlogn := Real.log_nonneg hn1
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL : 0 ≤ Real.log 2 + Real.log K + D * Real.log n := by positivity
  by_cases h : ∃ p : (Σ r : ℕ, Fin r → MvPolynomial (Ix κ) ℚ), IsSecBasis d.x n p.2
  swap
  · simp only [resChi, resCChi, dif_neg h, sub_zero, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) hL
  rw [ResSym.resChi_eq d n h]
  simp only [resCChi, dif_pos h]
  have hp := h.choose_spec
  generalize h.choose = p at hp ⊢
  obtain ⟨r, b⟩ := p
  have hb : IsSecBasis d.x n b := hp
  have hrk : (r : ℝ) = finrank ℤ (sec ℤ d.x n) := by exact_mod_cast hb.card_eq
  rw [resCGram_eq, Matrix.det_transpose, ← hrk]
  have hintG := integrable_dV d hb.1
  have hintH := ResSym.integrable_gram d hb.1
  have key : ∀ c : Fin r → ℂ,
      bNormSq d.dV (fun k y => secFun (b k) (resPt d y)) (fun y => wgt d.m n (resPt d y)) c ≤
        2 * bNormSq (ResSym.symMeasure d) (fun k => secFun (b k)) (wgt d.m n) c ∧
      bNormSq (ResSym.symMeasure d) (fun k => secFun (b k)) (wgt d.m n) c ≤
        K * (n : ℝ) ^ D *
          bNormSq d.dV (fun k y => secFun (b k) (resPt d y)) (fun y => wgt d.m n (resPt d y)) c := by
    intro c
    have := d.vol.1
    set g : (Ix κ → ℂ) → ℝ := fun z => ‖∑ i, c i * secFun (b i) z‖ ^ 2 * wgt d.m n z with hg
    have hnn : ∀ z, 0 ≤ g z := fun z =>
      mul_nonneg (by positivity) (inv_nonneg.mpr (pow_nonneg (d.m.nonneg z) _))
    have hcont : ContinuousOn g {0}ᶜ := continuousOn_normSq d.smooth b c
    have hdeg : ∀ (a : ℂ) z, a ≠ 0 → g (a • z) = g z := fun a z ha => isDegZero_normSq hb.1 c a z ha
    have eG : bNormSq d.dV (fun k y => secFun (b k) (resPt d y)) (fun y => wgt d.m n (resPt d y)) c =
        ∫ y, g (resPt d y) ∂d.dV := rfl
    have eH : bNormSq (ResSym.symMeasure d) (fun k => secFun (b k)) (wgt d.m n) c =
        2⁻¹ * ((∫ y, g (resPt d y) ∂d.dV) + ∫ y, g (conjPt (resPt d y)) ∂d.dV) := by
      rw [← smul_eq_mul, ← ResSym.integral_symMeasure d hcont hdeg]
      rfl
    have hA : 0 ≤ ∫ y, g (resPt d y) ∂d.dV := integral_nonneg fun y => hnn _
    have hB : 0 ≤ ∫ y, g (conjPt (resPt d y)) ∂d.dV := integral_nonneg fun y => hnn _
    refine ⟨by rw [eG, eH]; linarith, ?_⟩

    set f : MvPolynomial (Ix κ) ℂ := ∑ k, MvPolynomial.C (c k) * map (algebraMap ℚ ℂ) (b k) with hf
    have hfh : f.IsHomogeneous n := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
      obtain ⟨g', hg', hgb⟩ := hb.1 k
      rw [hgb, MvPolynomial.map_map]
      exact (hg'.map _).C_mul _
    have hevf : ∀ w, eval w f = ∑ i, c i * secFun (b i) w := by
      intro w
      simp [hf, secFun, map_sum]
    have hpt : ∀ w : Ix κ → ℂ, w ≠ 0 → ptNorm d.m (RingHom.id ℂ) n f w ^ 2 = g w := by
      intro w hw
      rw [ptNorm, MvPolynomial.map_id, hevf]
      simp only [hg, wgt]
      rw [div_pow, ← pow_mul, mul_comm n 2, div_eq_mul_inv]
    have hL2 : resolutionVolumeL2Complex d n f ^ 2 = ∫ y, g (resPt d y) ∂d.dV := by
      rw [resolutionVolumeL2Complex, Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _)]
      exact integral_congr_ae (Eventually.of_forall fun y => hpt _ (ResSym.resPt_mem_pts d y).1)
    have hpow : ((n : ℝ) ^ ((D : ℝ) / 2)) ^ 2 = (n : ℝ) ^ D := by
      rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),
        show (D : ℝ) / 2 * ((2 : ℕ) : ℝ) = (D : ℝ) by push_cast; ring, Real.rpow_natCast]
    set S := K * (n : ℝ) ^ D * ∫ y, g (resPt d y) ∂d.dV with hS
    have hsup : ∀ z ∈ pts (coordIdeal ℤ d.x), g z ≤ S := by
      intro z hz
      have h1 := hC n hn f hfh z hz
      have h0 : 0 ≤ ptNorm d.m (RingHom.id ℂ) n f z :=
        div_nonneg (norm_nonneg _) (pow_nonneg (d.m.nonneg z) _)
      have h2 := pow_le_pow_left₀ h0 h1 2
      rw [hpt z hz.1] at h2
      calc g z ≤ (C * (n : ℝ) ^ ((D : ℝ) / 2) * resolutionVolumeL2Complex d n f) ^ 2 := h2
        _ = C ^ 2 * (n : ℝ) ^ D * ∫ y, g (resPt d y) ∂d.dV := by rw [mul_pow, mul_pow, hpow, hL2]
        _ ≤ S := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hA
    have hi1 : Integrable (fun y => g (resPt d y)) d.dV :=
      integrableOn_univ.1 ((ResSym.continuous_degZero_resPt d hcont hdeg).continuousOn.integrableOn_compact
        isCompact_univ)
    have hi2 : Integrable (fun y => g (conjPt (resPt d y))) d.dV :=
      integrableOn_univ.1 ((ResSym.continuous_degZero_conj_resPt d hcont hdeg).continuousOn.integrableOn_compact
        isCompact_univ)
    have hS1 : ∫ y, g (resPt d y) ∂d.dV ≤ S := by
      have := integral_mono hi1 (integrable_const S) fun y => hsup _ (ResSym.resPt_mem_pts d y)
      simpa using this
    have hS2 : ∫ y, g (conjPt (resPt d y)) ∂d.dV ≤ S := by
      have := integral_mono hi2 (integrable_const S) fun y =>
        hsup _ (ResSym.conjPt_mem_pts (ResSym.resPt_mem_pts d y))
      simpa using this
    rw [eH, eG]
    rw [hS] at hS1 hS2
    linarith
  have hGpsd : (dVGram d n b).PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (bGram_isHermitian _ _ _) fun c => by
      rw [dVGram, dot_bGram _ _ _ hintG c]
      exact Complex.zero_le_real.mpr (integral_nonneg fun y =>
        mul_nonneg (by positivity) (inv_nonneg.mpr (pow_nonneg (d.m.nonneg _) _)))
  have hHpd := ResSym.posDef_gram d hb
  have d1 := re_det_le_of_quad hGpsd (bGram_isHermitian (ResSym.symMeasure d) (fun k => secFun (b k))
    (wgt d.m n)) 2 fun c => by
      rw [dVGram, quad_bGram _ _ _ hintG, quad_bGram _ _ _ hintH]
      exact (key c).1
  have d2 := re_det_le_of_quad hHpd.posSemidef (bGram_isHermitian d.dV
    (fun k y => secFun (b k) (resPt d y)) fun y => wgt d.m n (resPt d y)) (K * (n : ℝ) ^ D) fun c => by
      rw [quad_bGram _ _ _ hintG, quad_bGram _ _ _ hintH]
      exact (key c).2
  rw [← dVGram] at d2
  set G := dVGram d n b with hG
  set H := bGram (ResSym.symMeasure d) (fun k => secFun (b k)) (wgt d.m n) with hH
  have hHpos : 0 < H.det.re := by
    have := GroundTheory.Heights₂.Heights.MCDet.re_det_pos hHpd
    simpa using this
  have hKn : 0 < K * (n : ℝ) ^ D := by positivity
  have hGpos : 0 < G.det.re := by
    by_contra hle
    push Not at hle
    have : (K * (n : ℝ) ^ D) ^ r * G.det.re ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
    linarith
  have l1 : Real.log G.det.re ≤ r * Real.log 2 + Real.log H.det.re := by
    have := Real.log_le_log hGpos d1
    rwa [Real.log_mul (by positivity) hHpos.ne', Real.log_pow] at this
  have l2 : Real.log H.det.re ≤ r * (Real.log K + D * Real.log n) + Real.log G.det.re := by
    have := Real.log_le_log hHpos d2
    rwa [Real.log_mul (by positivity) hGpos.ne', Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_pow] at this
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have a1 := mul_nonneg hr0 hlog2
  have a2 := mul_nonneg hr0 (add_nonneg hlogK (mul_nonneg (Nat.cast_nonneg D) hlogn))
  rw [abs_le]
  constructor <;> nlinarith
end GroundTheory.Heights₂.Heights.HilbertSamuel.RealGramComparison
