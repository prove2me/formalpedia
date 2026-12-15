-- Prove2me | solution 1 for ElliottHalberstam.many_exceptional_of_not_ehLevel
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:29:03.074777+00:00
-- url     : https://prove2.me/submissions/71930a75-817b-45cf-b0d2-62b904892337

import Mathlib
import Definitions.hex_f1.hex_a6.Def_EH_Level05005
import Theorems.hex_df.hex_86.Thm_ElliottHalberstam_ehLevel_iff_exceptionalWeight
import Theorems.hex_20.hex_c7.Thm_ElliottHalberstam_exceptionalWeight_mul_le_card

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution {σ θ : ℝ} (hσ : σ < 1 / 2) (hθ : θ ≤ 1)
    (hf : ¬ EHLevel θ) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, ∀ K > (0 : ℝ), ∃ x : ℕ, N < x ∧ 2 < x ∧
      K * (x : ℝ) ^ σ / Real.log x ^ (A + 1) < ((exceptionalModuli σ θ A x).card : ℝ) := by
  have hn := mt (ehLevel_iff_exceptionalWeight hσ hθ).mpr hf
  unfold ExceptionalWeightBound at hn
  push Not at hn
  obtain ⟨A, hA, ha⟩ := hn
  refine ⟨A, hA, fun N K hK ↦ ?_⟩
  let f := fun y : ℕ ↦ exceptionalWeight σ θ A y * Real.log y ^ A
  obtain ⟨m, _, hm⟩ := exists_max_image (range (N + 1)) f (by simp)
  let C := max (3 * K) (f m)
  have hc : 3 * K ≤ C := le_max_left _ _
  obtain ⟨x, hx, hw⟩ := ha C (by linarith)
  have hx' : (2 : ℝ) < x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hla : 0 < Real.log x ^ A := by positivity
  have hbig : C < f x := (div_lt_iff₀ hla).mp hw
  have hN : N < x := by
    by_contra! h
    exact (not_lt.mpr ((hm x (mem_range.mpr (by omega))).trans (le_max_right _ _))) hbig
  refine ⟨x, hN, hx, ?_⟩
  rw [Real.rpow_add hl, Real.rpow_one, div_lt_iff₀ (by positivity)]
  have hw' := mul_lt_mul_of_pos_right (hc.trans_lt hbig) (Real.rpow_pos_of_pos hx0 σ)
  unfold f at hw'
  have hu := mul_le_mul_of_nonneg_right (exceptionalWeight_mul_le_card (σ := σ) hθ A hx) hla.le
  linarith only [hw', hu]
