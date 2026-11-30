-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lepskii_first_index_doubling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:53:35.662232+00:00
-- url     : https://prove2.me/submissions/dc539a98-b8f0-43b4-aed5-b5c0750b3239

import Mathlib
namespace QuantumOnePCA369.PauliPCA.ISaux
theorem istar_le_two (bmin b2 : ℝ) (i : ℕ) (hpos : 0 < bmin) (hmin : bmin ≤ b2) (hge : b2 ≤ 2 ^ i * bmin)
    (hfirst : ∀ j, j < i → 2 ^ j * bmin < b2) : 2 ^ i * bmin ≤ 2 * b2 := by
  have hb0 : 0 ≤ b2 := by linarith
  rcases i with _ | j
  · simp; linarith
  · have h := hfirst j (Nat.lt_succ_self j)
    rw [pow_succ]
    nlinarith
theorem top_threshold (bmin bmax : ℝ) (hmin : 0 < bmin) (hle : bmin ≤ bmax) :
    bmax ≤ 2 ^ (⌈Real.logb 2 (bmax / bmin)⌉₊) * bmin := by
  have hq : 0 < bmax / bmin := div_pos (hmin.trans_le hle) hmin
  have h1 : bmax / bmin = (2 : ℝ) ^ (Real.logb 2 (bmax / bmin)) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hq).symm
  have h2 : (2 : ℝ) ^ (Real.logb 2 (bmax / bmin)) ≤ (2 : ℝ) ^ ((⌈Real.logb 2 (bmax / bmin)⌉₊ : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h2
  have h3 : bmax / bmin ≤ 2 ^ (⌈Real.logb 2 (bmax / bmin)⌉₊) := by
    calc bmax / bmin = (2 : ℝ) ^ (Real.logb 2 (bmax / bmin)) := h1
      _ ≤ _ := h2
  rwa [div_le_iff₀ hmin] at h3
end QuantumOnePCA369.PauliPCA.ISaux
theorem solution :
    ∀ (bmin b2 : ℝ) (i : ℕ), 0 < bmin → bmin ≤ b2 → b2 ≤ 2 ^ i * bmin → (∀ j, j < i → 2 ^ j * bmin < b2) → 2 ^ i * bmin ≤ 2 * b2 := by
  intro bmin b2 i hpos hmin hge hfirst
  exact QuantumOnePCA369.PauliPCA.ISaux.istar_le_two bmin b2 i hpos hmin hge hfirst
