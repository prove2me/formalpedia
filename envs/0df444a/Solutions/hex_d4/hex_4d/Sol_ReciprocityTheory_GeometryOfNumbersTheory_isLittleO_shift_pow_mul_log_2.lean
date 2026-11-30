-- Prove2me | solution 2 for ReciprocityTheory.GeometryOfNumbersTheory.isLittleO_shift_pow_mul_log
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T17:59:40.660322+00:00
-- url     : https://prove2.me/submissions/23907bb7-a8d3-4fa6-8447-4c619c1b5563

import Definitions.hex_46.hex_37.Def_ReciprocityTheory_GeometryOfNumbers_AsymptoticSequences_DefectSt
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Mathlib.Tactic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open Filter Topology Asymptotics
theorem _root_.solution (D j : ℕ) :
    (fun n : ℕ => ((n + j : ℕ) : ℝ) ^ D * Real.log (((n + j : ℕ) : ℝ) + 1)) =o[atTop]
      fun n : ℕ => (n : ℝ) ^ (D + 1)  := by
  have hlog : (fun n : ℕ => Real.log (((n + j : ℕ) : ℝ) + 1)) =o[atTop] fun n : ℕ => (n : ℝ) := by
    have h1 : (fun x : ℝ => Real.log x) =o[atTop] fun x : ℝ => x := Real.isLittleO_log_id_atTop
    have ht : Tendsto (fun n : ℕ => ((n + j : ℕ) : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat j))
    refine (h1.comp_tendsto ht).trans_isBigO ?_
    refine IsBigO.of_bound ((j:ℝ)+2) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    simp only [Function.comp, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    push_cast
    nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have hpow : (fun n : ℕ => ((n + j : ℕ) : ℝ) ^ D) =O[atTop] fun n : ℕ => (n : ℝ) ^ D := by
    refine IsBigO.pow ?_ D
    refine IsBigO.of_bound ((j:ℝ)+1) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (1:ℝ) ≤ n := by exact_mod_cast hn
    simp only [Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    push_cast
    nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
  have := hpow.mul_isLittleO hlog
  simpa only [pow_succ] using this
