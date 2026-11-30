-- Prove2me | solution 1 for sqrtEntropy_eq_sqrt_log_card_of_optimal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:07:26.742683+00:00
-- url     : https://prove2.me/submissions/688e285b-e40a-4200-987e-ab33883ca550

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {eps : ℝ} {s : Set A} {t : Finset A}
    (heps : 0 < eps) (hs : TotallyBounded s)
    (hopt : (t.card : WithTop ℕ) = coveringNumber eps s) :
    sqrtEntropy eps s = Real.sqrt (Real.log t.card) := by
  unfold sqrtEntropy metricEntropy
  have hfin : coveringNumber eps s < ⊤ := coveringNumber_lt_top_of_totallyBounded heps hs
  -- The match on coveringNumber eps s
  split
  · -- Case: coveringNumber = ⊤ (contradicts hfin)
    rename_i h
    rw [h] at hfin
    exact absurd rfl (ne_of_lt hfin)
  · -- Case: coveringNumber = n
    rename_i n hn
    -- From hopt and hn, we have t.card = n
    have hcard : t.card = n := by
      rw [hn] at hopt
      exact WithTop.coe_injective hopt
    rw [hcard]
    -- metricEntropyOfNat n vs Real.log n
    unfold metricEntropyOfNat
    split_ifs with h1
    · -- Case n ≤ 1: metricEntropyOfNat = 0
      -- Real.log n ≤ 0 when n ≤ 1 for nat n, and sqrt 0 = 0
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_le_succ_iff, Nat.le_zero] at h1
        simp [h1]
    · -- Case n > 1: metricEntropyOfNat = Real.log n
      rfl
