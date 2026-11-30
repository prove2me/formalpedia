-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.PeriodAction.exists_eventually_int_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:43:22.699724+00:00
-- url     : https://prove2.me/submissions/275a9813-7e24-4496-8ab2-c5c0acfeb3aa

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_8e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PosSemidefOfIntQuadNonneg
import Definitions.hex_24.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodsModuleStructure
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_61.hex_19.Thm_GlobalTheory_HasQExpansion_tendsto
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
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



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.PeriodAction
open GroundTheory.Heights₂.Heights.Regular
namespace GlobalTheory.CompanionTheory.Ar.Flat.PeriodAction
theorem _root_.solution {X V J : Type*} [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [Fintype J] (v : X → J → V) (x₀ : X)
    (hv : ∀ i, ContinuousAt (fun x => v x i) x₀)
    (hind : ∀ r : J → ℝ, ∑ i, r i • v x₀ i = 0 → r = 0) :
    ∃ ε > (0 : ℝ), ∀ᶠ x in 𝓝 x₀, ∀ m : J → ℤ, ‖∑ i, (m i : ℝ) • v x i‖ < ε → m = 0 := by
  classical
  let T : (J → ℝ) →ₗ[ℝ] V := ∑ i, (LinearMap.proj i : (J → ℝ) →ₗ[ℝ] ℝ).smulRight (v x₀ i)
  have hT : ∀ r, T r = ∑ i, r i • v x₀ i := fun r => by simp [T, LinearMap.sum_apply]
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro r hr
    exact hind r (by rw [← hT]; exact hr)
  obtain ⟨K, hK0, hK⟩ := T.exists_antilipschitzWith hker
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK0
  have hb : ∀ r, ‖r‖ ≤ K * ‖T r‖ := fun r => by
    simpa [dist_zero_right] using hK.le_mul_dist r 0
  obtain ⟨N, hNdef⟩ : ∃ N : ℝ, N = Fintype.card J + 1 := ⟨_, rfl⟩
  have hN : 0 < N := by rw [hNdef]; positivity
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / (2 * K * N) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  refine ⟨1 / (2 * K), by positivity, ?_⟩
  have hev : ∀ᶠ x in 𝓝 x₀, ∀ i, ‖v x i - v x₀ i‖ < δ := by
    refine eventually_all.2 fun i => ?_
    have := (Metric.tendsto_nhds.1 (hv i).tendsto) δ hδ
    simpa [dist_eq_norm] using this
  filter_upwards [hev] with x hx m hm
  obtain ⟨r, hr⟩ : ∃ r : J → ℝ, r = fun i => (m i : ℝ) := ⟨_, rfl⟩
  have hm' : ‖∑ i, r i • v x i‖ < 1 / (2 * K) := by rw [hr]; exact hm
  have hsplit : T r = ∑ i, r i • v x i - ∑ i, r i • (v x i - v x₀ i) := by
    rw [hT, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_sub]; abel
  have herr : ‖∑ i, r i • (v x i - v x₀ i)‖ ≤ N * (‖r‖ * δ) := by
    calc ‖∑ i, r i • (v x i - v x₀ i)‖ ≤ ∑ i, ‖r i • (v x i - v x₀ i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : J, ‖r‖ * δ := Finset.sum_le_sum fun i _ => by
          rw [norm_smul]
          exact mul_le_mul (norm_le_pi_norm r i) (hx i).le (norm_nonneg _) (norm_nonneg _)
      _ = (Fintype.card J : ℝ) * (‖r‖ * δ) := by simp
      _ ≤ N * (‖r‖ * δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [hNdef]; linarith
  have h1 : ‖r‖ ≤ K * (‖∑ i, r i • v x i‖ + N * (‖r‖ * δ)) := by
    refine (hb r).trans (mul_le_mul_of_nonneg_left ?_ hKpos.le)
    rw [hsplit]
    exact (norm_sub_le _ _).trans (by linarith)
  have h2 : K * (N * (‖r‖ * δ)) = ‖r‖ / 2 := by
    rw [hδdef]; field_simp
  have h3 : K * ‖∑ i, r i • v x i‖ < 1 / 2 := by
    have := mul_lt_mul_of_pos_left hm' hKpos
    have h4 : K * (1 / (2 * K)) = 1 / 2 := by field_simp
    linarith
  have h5 : ‖r‖ < 1 := by
    rw [mul_add, h2] at h1
    linarith
  funext i
  have h6 : |(m i : ℝ)| < 1 := by
    have := (norm_le_pi_norm r i).trans_lt h5
    rw [hr] at this
    simpa [Real.norm_eq_abs] using this
  have h7 : |m i| < 1 := by exact_mod_cast h6
  simpa using Int.abs_lt_one_iff.1 h7
end GlobalTheory.CompanionTheory.Ar.Flat.PeriodAction
