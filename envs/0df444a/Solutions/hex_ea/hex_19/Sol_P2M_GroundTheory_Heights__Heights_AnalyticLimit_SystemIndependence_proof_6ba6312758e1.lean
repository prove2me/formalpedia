-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_proof_6ba6312758e1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:30:13.465869+00:00
-- url     : https://prove2.me/submissions/5a45d0e8-0125-4364-9f72-41fd3b2ea5e8

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_e8.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StDivisorNull
import Definitions.hex_ae.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StProductBounds
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Theorems.hex_b2.hex_40.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_bound_0cc52c28708e
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace SystemIndependence
theorem _root_.solution (hN : DivisorNull.Statement) (hE : ProductBounds.Statement) :
    SystemIndependence.Statement := by
  intro D X _ _ _ A R R' S S' g B hYo hg hφ hr Om C₁ th u hT
  obtain ⟨V, CE, K, _, hbd⟩ :=
    SystemIndependence.bound hN hE A R R' S S' g B hYo hg hφ hr Om C₁ th u hT
  have hell : Tendsto ell (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hlog : ∀ n : ℕ, Tendsto (fun y : ℝ => Real.log y ^ n / y) atTop (𝓝 0) := fun n => by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero
  have herr : ∀ c : ℝ, Tendsto (fun t => errE c t) (𝓝[>] 0) (𝓝 0) := fun c => by
    have h := ((hlog 1).comp hell).const_mul c
    rw [mul_zero] at h
    refine h.congr fun t => ?_
    simp [errE, Function.comp, mul_div_assoc]
  have hrp : Tendsto (fun t : ℝ => t ^ (1 / 3 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (1 / 3 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at h
    exact h.mono_left nhdsWithin_le_nhds
  have htail : Tendsto (fun t => CE * Real.log (ell t - B) ^ (D + 1) / (ell t - B))
      (𝓝[>] 0) (𝓝 0) := by
    have h := ((hlog (D + 1)).comp (tendsto_atTop_add_const_right _ (-B) hell)).const_mul CE
    rw [mul_zero] at h
    refine h.congr fun t => ?_
    simp [Function.comp, sub_eq_add_neg, mul_div_assoc]
  have hlim : Tendsto (fun t => (2 * t ^ (1 / 3 : ℝ) + errE |S.C| t + errE |S'.C| t) * V +
      K * (CE * Real.log (ell t - B) ^ (D + 1) / (ell t - B))) (𝓝[>] 0) (𝓝 0) := by
    have h := ((((hrp.const_mul 2).add (herr |S.C|)).add (herr |S'.C|)).mul_const V).add
      (htail.const_mul K)
    simpa using h
  refine squeeze_zero_norm' ?_ hlim
  have ev : ∀ L : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), L ≤ ell t := fun L => hell.eventually_ge_atTop L
  filter_upwards [self_mem_nhdsWithin, ev S.ell₀, ev S'.ell₀, ev 1, ev (Real.exp 1 + B)] with
    t ht h1 h2 h3 h4
  rw [Real.norm_eq_abs]
  exact hbd t ht h1 h2 h3 h4
end SystemIndependence
end GroundTheory.Heights₂.Heights.AnalyticLimit
