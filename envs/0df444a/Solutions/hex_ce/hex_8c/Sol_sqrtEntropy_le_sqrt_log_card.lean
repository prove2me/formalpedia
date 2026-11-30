-- Prove2me | solution 1 for sqrtEntropy_le_sqrt_log_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:10:50.437763+00:00
-- url     : https://prove2.me/submissions/d48a54ef-11cf-452d-b49e-9f329b19c96e

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Theorems.hex_f4.hex_79.Thm_sqrtEntropy_eq_sqrt_log_card_of_optimal
import Theorems.hex_e7.hex_df.Thm_exists_optimal_enet


set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {eps : ℝ} {s : Set A} {t : Finset A}
    (heps : 0 < eps) (hs : TotallyBounded s) (hnet : IsENet t eps s) :
    sqrtEntropy eps s ≤ Real.sqrt (Real.log t.card) := by
  -- Get optimal net
  obtain ⟨t_opt, hopt_net, hopt_card⟩ := exists_optimal_enet heps hs
  -- sqrtEntropy = √(log |t_opt|)
  have heq := sqrtEntropy_eq_sqrt_log_card_of_optimal heps hs hopt_card
  rw [heq]
  -- Need: √(log |t_opt|) ≤ √(log |t|)
  apply Real.sqrt_le_sqrt
  -- Need: log |t_opt| ≤ log |t|
  have hle : coveringNumber eps s ≤ (t.card : WithTop ℕ) := coveringNumber_le_card hnet
  rw [← hopt_card] at hle
  have hcard_le : t_opt.card ≤ t.card := WithTop.coe_le_coe.mp hle
  -- Cases for log monotonicity
  by_cases h_topt_le : t_opt.card ≤ 1
  · -- If |t_opt| ≤ 1, then log |t_opt| ≤ 0 ≤ log |t| (when |t| ≥ 1)
    have h_log_topt : Real.log (t_opt.card : ℝ) ≤ 0 := by
      interval_cases t_opt.card
      · simp
      · simp
    -- Need 0 ≤ log |t|
    by_cases ht_pos : t.card = 0
    · -- If |t| = 0, then |t_opt| = 0 too
      have : t_opt.card = 0 := Nat.eq_zero_of_le_zero (by omega : t_opt.card ≤ 0)
      simp [this, ht_pos]
    · push Not at ht_pos
      have ht_ge1 : 1 ≤ t.card := Nat.one_le_iff_ne_zero.mpr ht_pos
      by_cases ht_ge2 : 2 ≤ t.card
      · have : (1 : ℝ) ≤ t.card := by exact_mod_cast ht_ge1
        have hlog_t : 0 ≤ Real.log (t.card : ℝ) := Real.log_nonneg this
        linarith
      · push Not at ht_ge2
        have : t.card = 1 := by omega
        simp [this]
        exact h_log_topt
  · -- If |t_opt| > 1, use log monotonicity
    push Not at h_topt_le
    have h_topt_pos : 0 < t_opt.card := by omega
    apply Real.log_le_log
    · exact Nat.cast_pos.mpr h_topt_pos
    · exact Nat.cast_le.mpr hcard_le
