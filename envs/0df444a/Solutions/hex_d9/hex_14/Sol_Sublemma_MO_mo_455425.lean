-- Prove2me | solution 1 for Sublemma.MO.mo_455425
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T20:52:45.874513+00:00
-- url     : https://prove2.me/submissions/5a32bb49-de4b-40f9-919c-4b0982c7e07a

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false

theorem solution : Function.Bijective (fun x : ℝ => x + 1) ∧
    Function.Bijective (fun x : ℝ => x ^ 101 + x ^ 3 + 17) := by
  constructor
  · constructor
    · intro a b h
      simpa using h
    · intro y
      exact ⟨y - 1, by simp⟩
  · have hmono : StrictMono (fun x : ℝ => x ^ 101 + x ^ 3 + 17) := by
      have h1 : StrictMono (fun x : ℝ => x ^ 101) := Odd.strictMono_pow (by decide)
      have h3 : StrictMono (fun x : ℝ => x ^ 3) := Odd.strictMono_pow (by decide)
      exact (h1.add h3).add_const 17
    have hcont : Continuous (fun x : ℝ => x ^ 101 + x ^ 3 + 17) := by fun_prop
    refine ⟨hmono.injective, hcont.surjective ?_ ?_⟩
    · apply Filter.tendsto_atTop_mono' Filter.atTop _ Filter.tendsto_id
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      have e1 : x ≤ x ^ 101 := le_self_pow₀ hx (by norm_num)
      have e3 : 0 ≤ x ^ 3 := by positivity
      show x ≤ x ^ 101 + x ^ 3 + 17
      linarith
    · apply Filter.tendsto_atBot_mono' Filter.atBot _
        (Filter.tendsto_atBot_add_const_right Filter.atBot (17 : ℝ) Filter.tendsto_id)
      filter_upwards [Filter.eventually_le_atBot (-1 : ℝ)] with x hx
      have e3 : x ^ 3 ≤ x := by nlinarith [sq_nonneg x, sq_nonneg (x + 1)]
      have e101 : x ^ 101 ≤ 0 := (Odd.pow_nonpos_iff (by decide)).mpr (by linarith)
      show x ^ 101 + x ^ 3 + 17 ≤ x + 17
      linarith
