-- Prove2me | solution 1 for Complex.hasSum_ascPochhammer_mul_pow_div_factorial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:05:15.071985+00:00
-- url     : https://prove2.me/submissions/3fb788aa-36f0-421c-bdb1-16a4cfa6b067

module
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.RingTheory.Binomial
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Theorems.hex_17.hex_9b.Thm_Complex_ascPochhammer_eval_div_factorial

set_option autoImplicit true
@[expose] public section
open scoped Topology
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution (a t : ℂ) (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦
      (ascPochhammer ℂ n).eval a / (n.factorial : ℂ) * t ^ n)
      (1 / (1 - t) ^ a) := by
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero a).hasSum
    (show t ∈ Metric.eball (0 : ℂ) 1 by
      simp only [Metric.mem_eball, edist_zero_right]
      rw [enorm_eq_nnnorm]
      exact_mod_cast ht)
  have hmulti : HasSum (fun n : ℕ ↦ Ring.multichoose a n * t ^ n)
      (1 / (1 - t) ^ a) := by
    simpa [FormalMultilinearSeries.ofScalars, Ring.multichoose_eq] using h
  convert hmulti using 1 with n
  funext n
  congr 1
  exact ascPochhammer_eval_div_factorial a n
end Complex
