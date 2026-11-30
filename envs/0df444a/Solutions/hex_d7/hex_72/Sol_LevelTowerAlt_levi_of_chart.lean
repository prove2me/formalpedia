-- Prove2me | solution 1 for LevelTowerAlt.levi_of_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:21:13.427193+00:00
-- url     : https://prove2.me/submissions/4288a503-2311-4688-b1a8-440bef584ce3

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_b6.hex_00.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConeTangentLiftInChart
import Definitions.hex_41.hex_da.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConeTangentLiftInChartStatement
import Definitions.hex_83.hex_88.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ContDiffAtLogH
import Definitions.hex_e0.hex_d8.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_LeviNonnegSemipositiveLine
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_b4.hex_b7.Thm_GlobalTheory_dlogWedge_empty
import Theorems.hex_12.hex_20.Thm_GlobalTheory_fracKaehlerBasis_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_7f.hex_35.Thm_GlobalTheory_ordTop_vw_zero
import Theorems.hex_49.hex_1b.Thm_GlobalTheory_topFormCoeff_topFormGen
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_6c.hex_64.Thm_LevelTowerAlt_contDiffAt_log_h
import Theorems.hex_66.hex_28.Thm_LevelTowerAlt_levi_add_re
import Theorems.hex_02.hex_da.Thm_LevelTowerAlt_levi_disc
import Theorems.hex_54.hex_77.Thm_LevelTowerAlt_log_h_smul
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_4a.hex_37.Thm_P2M_GlobalTheory_formMap__Multi_014b852379ac
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.dlogWedge_empty
attribute [local simp] GlobalTheory.fracKaehlerBasis_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.ordTop_vw_zero
attribute [local simp] GlobalTheory.topFormCoeff_topFormGen
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_formMap__Multi_014b852379ac
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {P : Ideal (MRing J)}
namespace LevelTowerAlt
theorem _root_.solution {n : ℕ} {Bd : Set ((Σ k, J k) → ℂ)} (χ : SncChart P n Bd) {A : HermLine J}
    (hA : IsSmoothHerm A) {t u : Fin n → ℂ} (ht : t ∈ Metric.ball (0 : Fin n → ℂ) 1) {c c' : K → ℂ}
    (hc : ∀ k, c k ≠ 0) {w : (Σ k, J k) → ℂ}
    (hw : torusSmul c⁻¹ w = fderiv ℂ χ.γ t u + torusSmul c' (χ.γ t)) :
    levi (fun z => Real.log (A.h z)) (torusSmul c (χ.γ t)) w = levi (fun t' => Real.log (A.h (χ.γ t'))) t u := by
  have hγ := χ.analytic t ht
  have hz := (χ.mem t ht).1
  have hℓa : AnalyticAt ℂ (fun ζ : ℂ => t + ζ • u) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hℓ0 : t + (0 : ℂ) • u = t := by simp
  have hℓd : HasDerivAt (fun ζ : ℂ => t + ζ • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const u).const_add t
  have hγ' : AnalyticAt ℂ χ.γ (t + (0 : ℂ) • u) := by rw [hℓ0]; exact hγ
  have hga : AnalyticAt ℂ (fun ζ : ℂ => χ.γ (t + ζ • u)) 0 :=
    AnalyticAt.comp (g := χ.γ) (f := fun ζ : ℂ => t + ζ • u) hγ' hℓa
  have hgd : HasDerivAt (fun ζ : ℂ => χ.γ (t + ζ • u)) (fderiv ℂ χ.γ t u) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hγ.differentiableAt.hasFDerivAt hℓd hℓ0.symm
  have hψ : ContDiffAt ℝ 2 (fun t' => Real.log (A.h (χ.γ t'))) t := by
    have hR : AnalyticAt ℝ χ.γ t := hγ.restrictScalars
    exact ContDiffAt.comp (g := fun z => Real.log (A.h z)) t (contDiffAt_log_h hA hz) hR.contDiffAt
  let δ : ℂ → (Σ k, J k) → ℂ := fun ζ => torusSmul (fun k => c k * Complex.exp (ζ * c' k)) (χ.γ (t + ζ • u))
  have hδa : AnalyticAt ℂ δ 0 := analyticAt_pi_iff.2 fun p =>
    (analyticAt_const.mul (analyticAt_id.mul analyticAt_const).cexp).mul (analyticAt_pi_iff.1 hga p)
  have hδ0 : δ 0 = torusSmul c (χ.γ t) := by
    funext p
    simp [δ, torusSmul]
  have hδd : HasDerivAt δ w 0 := by
    refine hasDerivAt_pi.2 fun p => ?_
    have h1 := (((hasDerivAt_id (0 : ℂ)).mul_const (c' p.1)).cexp.const_mul (c p.1)).mul (hasDerivAt_pi.1 hgd p)
    have h2 : (c p.1)⁻¹ * w p = fderiv ℂ χ.γ t u p + c' p.1 * χ.γ t p := congrFun hw p
    have h3 : w p = c p.1 * (fderiv ℂ χ.γ t u p + c' p.1 * χ.γ t p) := by
      rw [← h2, mul_inv_cancel_left₀ (hc p.1)]
    refine HasDerivAt.congr_deriv h1 ?_
    rw [h3]
    simp
    ring
  have hcz : ∀ k, ∃ i, torusSmul c (χ.γ t) ⟨k, i⟩ ≠ 0 := fun k => (hz k).imp fun i hi => mul_ne_zero (hc k) hi
  rw [levi_disc hδa hδd hδ0 (contDiffAt_log_h hA hcz), levi_disc hℓa hℓd hℓ0 hψ]
  have hp : AnalyticAt ℂ (fun s : Fin 1 → ℂ => s 0) 0 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt 0
  have hq : AnalyticAt ℂ (fun s : Fin 1 → ℂ => t + s 0 • u) 0 := analyticAt_const.add (hp.smul analyticAt_const)
  have hq0 : t + (0 : Fin 1 → ℂ) 0 • u = t := by simp
  refine levi_add_re (G := fun s => ∑ k, (A.a k : ℂ) * ((Real.log ‖c k‖ : ℝ) + s 0 * c' k)) ?_
    (Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (analyticAt_const.add (hp.mul analyticAt_const))) ?_ _
  · have hR : AnalyticAt ℝ (fun s : Fin 1 → ℂ => t + s 0 • u) 0 := hq.restrictScalars
    exact ContDiffAt.comp (g := fun t' => Real.log (A.h (χ.γ t'))) (f := fun s : Fin 1 → ℂ => t + s 0 • u) 0
      (by rw [hq0]; exact hψ) hR.contDiffAt
  · have hq1 : t + (0 : Fin 1 → ℂ) 0 • u ∈ Metric.ball (0 : Fin n → ℂ) 1 := by rw [hq0]; exact ht
    filter_upwards [hq.continuousAt.eventually (Metric.isOpen_ball.mem_nhds hq1)] with s hs
    rw [show δ (s 0) = torusSmul (fun k => c k * Complex.exp (s 0 * c' k)) (χ.γ (t + s 0 • u)) from rfl,
      log_h_smul A (χ.mem _ hs).1 fun k => mul_ne_zero (hc k) (Complex.exp_ne_zero _), Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (hc k)) (norm_ne_zero_iff.2 (Complex.exp_ne_zero _)),
      Complex.norm_exp, Real.log_exp, ← Complex.ofReal_intCast, Complex.re_ofReal_mul, Complex.add_re,
      Complex.ofReal_re]
end LevelTowerAlt
