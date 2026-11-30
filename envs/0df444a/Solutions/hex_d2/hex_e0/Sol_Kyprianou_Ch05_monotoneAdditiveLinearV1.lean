-- Prove2me | solution 1 for Kyprianou.Ch05.monotoneAdditiveLinearV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:26:55.896537+00:00
-- url     : https://prove2.me/submissions/35c9bafd-c6ec-424f-865e-623cd8ae3a11

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Module.Rat
import Mathlib.Topology.Basic
open Filter Set
open scoped Topology
set_option autoImplicit false
/-- A monotone additive real function is linear. -/
theorem solution (f : Real → Real) (ha : ∀ x y, f (x+y) = f x+f y)
    (hm : Monotone f) : ∀ x, f x = x*f 1 := by
  have hz : f 0 = 0 := by
    have h := ha 0 0
    rw [zero_add] at h
    linarith
  let F : Real →+ Real := { toFun := f, map_zero' := hz, map_add' := ha }
  have hq (q : ℚ) : f (q : Real) = (q : Real)*f 1 := by
    simpa [F,smul_eq_mul] using
      map_ratCast_smul F Real Real q (1 : Real)
  have hpos : 0 ≤ f 1 := hz ▸ hm (show (0 : Real) ≤ 1 by norm_num)
  intro x
  by_cases h0 : f 1 = 0
  · obtain ⟨q,hq1,hq2⟩ := exists_rat_btwn (lt_add_one x)
    obtain ⟨r,hr1,hr2⟩ := exists_rat_btwn (sub_one_lt x)
    have h1 := hm hq1.le
    have h2 := hm hr2.le
    rw [hq q,h0,mul_zero] at h1
    rw [hq r,h0,mul_zero] at h2
    simp [h0]
    linarith
  · have hp : 0 < f 1 := lt_of_le_of_ne hpos (Ne.symm h0)
    apply le_antisymm
    · by_contra! h
      obtain ⟨q,h1,h2⟩ := exists_rat_btwn ((lt_div_iff₀ hp).2 h)
      have h3 := hm h1.le
      rw [hq q] at h3
      have h4 := (lt_div_iff₀ hp).1 h2
      linarith
    · by_contra! h
      obtain ⟨q,h1,h2⟩ := exists_rat_btwn ((div_lt_iff₀ hp).2 h)
      have h3 := hm h2.le
      rw [hq q] at h3
      have h4 := (div_lt_iff₀ hp).1 h1
      linarith
