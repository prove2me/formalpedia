-- Prove2me | solution 1 for MomentAmbiguitySecretary.Secretary.Supplement.randomized_order_domination
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:23.178641+00:00
-- url     : https://prove2.me/submissions/be15991c-8171-4fe1-bbd9-e025fc6d43fc

import Definitions.hex_85.hex_9c.Def_MomentAmbiguitySecretary_Secretary_Supplement_Newsvendor

open MeasureTheory Set Filter
open scoped NNReal ENNReal BigOperators Topology
open MomentAmbiguitySecretary.Secretary
open MomentAmbiguitySecretary.Secretary.Supplement

theorem solution (ψ : Distribution) (hψ : FiniteMean (ψ : Measure ℝ≥0))
    (β : ℝ) (hβ : β ∈ Icc 0 1) (lottery : OrderLaw) :
    Integrable (fun q : ℝ≥0 => profit (ψ : Measure ℝ≥0) β q)
      (lottery.val : Measure ℝ≥0) ∧
    randomizedProfit (ψ : Measure ℝ≥0) β lottery ≤
      profit (ψ : Measure ℝ≥0) β (meanOrder lottery) := by
  -- The cost is linear in the order for every real β.
  clear hβ
  let μ : Measure ℝ≥0 := lottery.val
  let ν : Measure ℝ≥0 := ψ
  have hq : Integrable (fun q : ℝ≥0 => (q : ℝ)) μ := lottery.property
  change Integrable (fun d : ℝ≥0 => (d : ℝ)) ν at hψ
  let f := fun q d : ℝ≥0 => min (q : ℝ) (d : ℝ) - (1 - β) * (q : ℝ)
  have hf : Integrable (Function.uncurry f) (μ.prod ν) := by
    have h₁ := hq.comp_fst ν
    exact (h₁.inf (hψ.comp_snd μ)).sub (h₁.const_mul (1 - β))
  simp only [randomizedProfit, profit, BlockchainNV.profit, one_mul, zero_mul, add_zero]
  refine ⟨hf.integral_prod_left, (integral_integral_swap hf).trans_le ?_⟩
  have hm : Integrable (fun d : ℝ≥0 =>
      min (meanOrder lottery) (d : ℝ) - (1 - β) * meanOrder lottery) ν :=
    ((integrable_const (meanOrder lottery)).inf hψ).sub (integrable_const _)
  refine integral_mono hf.integral_prod_right hm ?_
  intro d
  have hd : Integrable (fun _ : ℝ≥0 => (d : ℝ)) μ := integrable_const _
  have hmin : Integrable (fun q : ℝ≥0 => min (q : ℝ) (d : ℝ)) μ := hq.inf hd
  change (∫ q : ℝ≥0, min (q : ℝ) (d : ℝ) - (1 - β) * (q : ℝ) ∂μ) ≤
    min (meanOrder lottery) (d : ℝ) - (1 - β) * meanOrder lottery
  rw [integral_sub hmin (hq.const_mul (1 - β)), integral_const_mul]
  refine sub_le_sub (le_min ?_ ?_) le_rfl
  · exact integral_mono hmin hq (fun q => min_le_left _ _)
  · simpa using integral_mono hmin hd (fun q => min_le_right _ _)
