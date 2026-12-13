-- Prove2me | solution 1 for BigOSpeedrun.PrimitiveRoots.not_bound_of_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-13T19:03:12.583967+00:00
-- url     : https://prove2.me/submissions/471ab376-7dcf-4bf2-9139-e30f03d2f06f

import Definitions.hex_b5.hex_2e.Def_PSubmissionControls2
import Mathlib.Tactic
set_option autoImplicit false
open Filter
open scoped Classical Topology
open BigOSpeedrun.PrimitiveRoots

/-- Chebyshev's upper bound rules out an exponent below one. -/
theorem solution {a : ℚ} (ha : a < 1) : ¬ Bound a := by
  intro h
  obtain ⟨c, X, hc, hX, h⟩ := h (-2) (by norm_num) (by
    rintro ⟨z, hz⟩
    nlinarith [mul_self_nonneg z])
  have ha' : 0 < 1 - (a : ℝ) := by exact sub_pos.mpr (by exact_mod_cast ha)
  have ht : Tendsto (fun x : ℝ => Real.log x ^ (1 - (a : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop ha').comp Real.tendsto_log_atTop
  have hlarge := (tendsto_atTop.1 ht) (2 * Real.log 4 / c + 1)
  obtain ⟨x, hlarge, hx⟩ := (hlarge.and (eventually_ge_atTop X)).exists
  have hx2 := hX.trans hx
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_pos (by linarith : 1 < x)
  have hlow := (div_le_iff₀ (Real.rpow_pos_of_pos hlog (a : ℝ))).1 (h x hx)
  have hjoint :
      (c * x) * Real.log x ^ (1 - (a : ℝ)) ≤ ((openPrimes (-2) x).card : ℝ) * Real.log x := by
    calc
      _ ≤ (((openPrimes (-2) x).card : ℝ) * Real.log x ^ (a : ℝ)) *
          Real.log x ^ (1 - (a : ℝ)) :=
        mul_le_mul_of_nonneg_right hlow (Real.rpow_nonneg hlog.le _)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hlog, add_sub_cancel]
        simp
  have hle : c * Real.log x ^ (1 - (a : ℝ)) ≤ 2 * Real.log 4 := by
    apply le_of_mul_le_mul_right _ hx0
    calc
      _ = (c * x) * Real.log x ^ (1 - (a : ℝ)) := by ring
      _ ≤ _ := hjoint.trans (dyadic_card_mul_log_le (-2) hx2)
  have hstrict : 2 * Real.log 4 < c * Real.log x ^ (1 - (a : ℝ)) := by
    have hl : 2 * Real.log 4 / c < Real.log x ^ (1 - (a : ℝ)) := by linarith
    simpa [mul_comm] using (div_lt_iff₀ hc).1 hl
  exact (not_lt_of_ge hle) hstrict

