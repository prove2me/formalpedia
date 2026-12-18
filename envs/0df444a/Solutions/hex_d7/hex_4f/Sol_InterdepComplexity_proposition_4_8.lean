-- Prove2me | solution 1 for InterdepComplexity.proposition_4_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:07:50.682486+00:00
-- url     : https://prove2.me/submissions/d9c852a3-f3d8-4738-8ebf-7a2b0d043434

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model

-- ===== Solutions/P48/Core.lean =====
section
set_option autoImplicit false

namespace InterdepComplexity.P48

/-- twice the base vertex: `TT i a b c = 2 x_i(a,b,c)` for `n = k = 3` -/
def TT (i a b c : ℕ) : ℕ :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 0, 0, 0, 0, 0, 2, 1, 2, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 2, 2, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 1, 1, 2, 0, 0, 2, 0, 0, 0, 0, 0, 2, 1, 1, 1].getD (i * 27 + a * 9 + b * 3 + c) 0

theorem TT_sum : ∀ a b c : Fin 3, TT 0 a b c + TT 1 a b c + TT 2 a b c = 2 := by decide

theorem TT_mono0 : ∀ a a' b c : Fin 3, a < a' → TT 0 a b c ≤ TT 0 a' b c := by decide
theorem TT_mono1 : ∀ a b b' c : Fin 3, b < b' → TT 1 a b c ≤ TT 1 a b' c := by decide
theorem TT_mono2 : ∀ a b c c' : Fin 3, c < c' → TT 2 a b c ≤ TT 2 a b c' := by decide

set_option maxHeartbeats 4000000 in
theorem core (Y : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hsum : ∀ a b c, a ≤ 2 → b ≤ 2 → c ≤ 2 → Y 0 a b c + Y 1 a b c + Y 2 a b c = 1)
    (hzero : ∀ i a b c, i ≤ 2 → a ≤ 2 → b ≤ 2 → c ≤ 2 → TT i a b c = 0 → Y i a b c = 0)
    (hl0 : ∀ a a' b c, a < a' → a' ≤ 2 → b ≤ 2 → c ≤ 2 → TT 0 a b c = TT 0 a' b c →
      Y 0 a b c = Y 0 a' b c)
    (hl1 : ∀ a b b' c, b < b' → a ≤ 2 → b' ≤ 2 → c ≤ 2 → TT 1 a b c = TT 1 a b' c →
      Y 1 a b c = Y 1 a b' c)
    (hl2 : ∀ a b c c', c < c' → a ≤ 2 → b ≤ 2 → c' ≤ 2 → TT 2 a b c = TT 2 a b c' →
      Y 2 a b c = Y 2 a b c') :
    ∀ i a b c, i ≤ 2 → a ≤ 2 → b ≤ 2 → c ≤ 2 → Y i a b c = (TT i a b c : ℝ) / 2 := by
  have l0_1_0_1_2 := hl0 1 2 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have l0_1_1_0_2 := hl0 1 2 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have l1_1_0_1_1 := hl1 1 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have l1_2_0_1_1 := hl1 2 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have l1_2_0_1_2 := hl1 2 0 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have l1_2_1_0_2 := hl1 2 1 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have l1_2_1_1_2 := hl1 2 1 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have l2_1_1_0_1 := hl2 1 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have l2_2_1_0_1 := hl2 2 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have l2_2_2_0_1 := hl2 2 2 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have l2_2_2_0_2 := hl2 2 2 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have l2_2_2_1_2 := hl2 2 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have s_0_0_0 := hsum 0 0 0 (by norm_num) (by norm_num) (by norm_num)
  have s_0_0_1 := hsum 0 0 1 (by norm_num) (by norm_num) (by norm_num)
  have s_0_0_2 := hsum 0 0 2 (by norm_num) (by norm_num) (by norm_num)
  have s_0_1_0 := hsum 0 1 0 (by norm_num) (by norm_num) (by norm_num)
  have s_0_1_1 := hsum 0 1 1 (by norm_num) (by norm_num) (by norm_num)
  have s_0_1_2 := hsum 0 1 2 (by norm_num) (by norm_num) (by norm_num)
  have s_0_2_0 := hsum 0 2 0 (by norm_num) (by norm_num) (by norm_num)
  have s_0_2_1 := hsum 0 2 1 (by norm_num) (by norm_num) (by norm_num)
  have s_0_2_2 := hsum 0 2 2 (by norm_num) (by norm_num) (by norm_num)
  have s_1_0_0 := hsum 1 0 0 (by norm_num) (by norm_num) (by norm_num)
  have s_1_0_1 := hsum 1 0 1 (by norm_num) (by norm_num) (by norm_num)
  have s_1_0_2 := hsum 1 0 2 (by norm_num) (by norm_num) (by norm_num)
  have s_1_1_0 := hsum 1 1 0 (by norm_num) (by norm_num) (by norm_num)
  have s_1_1_1 := hsum 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  have s_1_1_2 := hsum 1 1 2 (by norm_num) (by norm_num) (by norm_num)
  have s_1_2_0 := hsum 1 2 0 (by norm_num) (by norm_num) (by norm_num)
  have s_1_2_1 := hsum 1 2 1 (by norm_num) (by norm_num) (by norm_num)
  have s_1_2_2 := hsum 1 2 2 (by norm_num) (by norm_num) (by norm_num)
  have s_2_0_0 := hsum 2 0 0 (by norm_num) (by norm_num) (by norm_num)
  have s_2_0_1 := hsum 2 0 1 (by norm_num) (by norm_num) (by norm_num)
  have s_2_0_2 := hsum 2 0 2 (by norm_num) (by norm_num) (by norm_num)
  have s_2_1_0 := hsum 2 1 0 (by norm_num) (by norm_num) (by norm_num)
  have s_2_1_1 := hsum 2 1 1 (by norm_num) (by norm_num) (by norm_num)
  have s_2_1_2 := hsum 2 1 2 (by norm_num) (by norm_num) (by norm_num)
  have s_2_2_0 := hsum 2 2 0 (by norm_num) (by norm_num) (by norm_num)
  have s_2_2_1 := hsum 2 2 1 (by norm_num) (by norm_num) (by norm_num)
  have s_2_2_2 := hsum 2 2 2 (by norm_num) (by norm_num) (by norm_num)
  have z_0_0_0_0 := hzero 0 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_0_0_0_1 := hzero 0 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_0_0_0_2 := hzero 0 0 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_0_0_1_0 := hzero 0 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_0_0_1_1 := hzero 0 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_0_0_1_2 := hzero 0 0 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_0_0_2_0 := hzero 0 0 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_0_0_2_1 := hzero 0 0 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_0_0_2_2 := hzero 0 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_0_1_1_1 := hzero 0 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_0_1_1_2 := hzero 0 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_0_1_2_0 := hzero 0 1 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_0_1_2_1 := hzero 0 1 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_0_1_2_2 := hzero 0 1 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_0_2_1_2 := hzero 0 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_0_2_2_0 := hzero 0 2 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_0_2_2_1 := hzero 0 2 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_1_0_0_0 := hzero 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_1_0_0_1 := hzero 1 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_1_0_0_2 := hzero 1 0 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_1_0_1_0 := hzero 1 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_1_0_1_1 := hzero 1 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_1_0_1_2 := hzero 1 0 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_1_0_2_0 := hzero 1 0 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_1_0_2_1 := hzero 1 0 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_1_0_2_2 := hzero 1 0 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_1_1_0_0 := hzero 1 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_1_1_0_2 := hzero 1 1 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_1_1_1_0 := hzero 1 1 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_1_1_1_2 := hzero 1 1 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_1_1_2_2 := hzero 1 1 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_1_2_0_0 := hzero 1 2 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_1_2_0_2 := hzero 1 2 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_1_2_1_2 := hzero 1 2 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_1_2_2_2 := hzero 1 2 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_2_1_0_0 := hzero 2 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_2_1_0_1 := hzero 2 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_2_1_0_2 := hzero 2 1 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_2_1_2_0 := hzero 2 1 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_2_1_2_1 := hzero 2 1 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_2_2_0_0 := hzero 2 2 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_2_2_0_1 := hzero 2 2 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_2_2_0_2 := hzero 2 2 0 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_2_2_1_0 := hzero 2 2 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have z_2_2_1_1 := hzero 2 2 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide)
  have v_0_0_0_0 : Y 0 0 0 0 = (TT 0 0 0 0 : ℝ) / 2 := by
    rw [show TT 0 0 0 0 = 0 from rfl]; push_cast
    linear_combination (1) * z_0_0_0_0
  have v_0_0_0_1 : Y 0 0 0 1 = (TT 0 0 0 1 : ℝ) / 2 := by
    rw [show TT 0 0 0 1 = 0 from rfl]; push_cast
    linear_combination (1) * z_0_0_0_1
  have v_0_0_0_2 : Y 0 0 0 2 = (TT 0 0 0 2 : ℝ) / 2 := by
    rw [show TT 0 0 0 2 = 0 from rfl]; push_cast
    linear_combination (1) * z_0_0_0_2
  have v_0_0_1_0 : Y 0 0 1 0 = (TT 0 0 1 0 : ℝ) / 2 := by
    rw [show TT 0 0 1 0 = 0 from rfl]; push_cast
    linear_combination (1) * z_0_0_1_0
  have v_0_0_1_1 : Y 0 0 1 1 = (TT 0 0 1 1 : ℝ) / 2 := by
    rw [show TT 0 0 1 1 = 0 from rfl]; push_cast
    linear_combination (1) * z_0_0_1_1
  have v_0_0_1_2 : Y 0 0 1 2 = (TT 0 0 1 2 : ℝ) / 2 := by
    rw [show TT 0 0 1 2 = 0 from rfl]; push_cast
    linear_combination (1) * z_0_0_1_2
  have v_0_0_2_0 : Y 0 0 2 0 = (TT 0 0 2 0 : ℝ) / 2 := by
    rw [show TT 0 0 2 0 = 0 from rfl]; push_cast
    linear_combination (1) * z_0_0_2_0
  have v_0_0_2_1 : Y 0 0 2 1 = (TT 0 0 2 1 : ℝ) / 2 := by
    rw [show TT 0 0 2 1 = 0 from rfl]; push_cast
    linear_combination (1) * z_0_0_2_1
  have v_0_0_2_2 : Y 0 0 2 2 = (TT 0 0 2 2 : ℝ) / 2 := by
    rw [show TT 0 0 2 2 = 0 from rfl]; push_cast
    linear_combination (1) * z_0_0_2_2
  have v_0_1_0_0 : Y 0 1 0 0 = (TT 0 1 0 0 : ℝ) / 2 := by
    rw [show TT 0 1 0 0 = 2 from rfl]; push_cast
    linear_combination (1) * s_1_0_0 + (-1) * z_1_1_0_0 + (-1) * z_2_1_0_0
  have v_0_1_0_1 : Y 0 1 0 1 = (TT 0 1 0 1 : ℝ) / 2 := by
    rw [show TT 0 1 0 1 = 1 from rfl]; push_cast
    linear_combination (1/2) * s_1_0_1 + (1/2) * s_1_1_0 + (-1/2) * s_1_1_1 + (1/2) * s_2_0_1 + (-1/2) * s_2_1_0 + (1/2) * s_2_2_0 + (-1/2) * s_2_2_1 + (1/2) * l0_1_0_1_2 + (-1/2) * l0_1_1_0_2 + (1/2) * z_0_1_1_1 + (-1/2) * z_0_2_2_0 + (1/2) * z_0_2_2_1 + (-1/2) * l1_1_0_1_1 + (-1/2) * z_1_1_1_0 + (-1/2) * l1_2_0_1_2 + (1/2) * l1_2_1_0_2 + (-1/2) * z_2_1_0_1 + (-1/2) * l2_1_1_0_1 + (-1/2) * z_2_2_0_1 + (1/2) * z_2_2_1_0 + (-1/2) * l2_2_2_0_1
  have v_0_1_0_2 : Y 0 1 0 2 = (TT 0 1 0 2 : ℝ) / 2 := by
    rw [show TT 0 1 0 2 = 2 from rfl]; push_cast
    linear_combination (1) * s_1_0_2 + (-1) * z_1_1_0_2 + (-1) * z_2_1_0_2
  have v_0_1_1_0 : Y 0 1 1 0 = (TT 0 1 1 0 : ℝ) / 2 := by
    rw [show TT 0 1 1 0 = 1 from rfl]; push_cast
    linear_combination (1/2) * s_1_0_1 + (1/2) * s_1_1_0 + (-1/2) * s_1_1_1 + (-1/2) * s_2_0_1 + (1/2) * s_2_1_0 + (-1/2) * s_2_2_0 + (1/2) * s_2_2_1 + (-1/2) * l0_1_0_1_2 + (1/2) * l0_1_1_0_2 + (1/2) * z_0_1_1_1 + (1/2) * z_0_2_2_0 + (-1/2) * z_0_2_2_1 + (-1/2) * l1_1_0_1_1 + (-1/2) * z_1_1_1_0 + (1/2) * l1_2_0_1_2 + (-1/2) * l1_2_1_0_2 + (-1/2) * z_2_1_0_1 + (-1/2) * l2_1_1_0_1 + (1/2) * z_2_2_0_1 + (-1/2) * z_2_2_1_0 + (1/2) * l2_2_2_0_1
  have v_0_1_1_1 : Y 0 1 1 1 = (TT 0 1 1 1 : ℝ) / 2 := by
    rw [show TT 0 1 1 1 = 0 from rfl]; push_cast
    linear_combination (1) * z_0_1_1_1
  have v_0_1_1_2 : Y 0 1 1 2 = (TT 0 1 1 2 : ℝ) / 2 := by
    rw [show TT 0 1 1 2 = 0 from rfl]; push_cast
    linear_combination (1) * z_0_1_1_2
  have v_0_1_2_0 : Y 0 1 2 0 = (TT 0 1 2 0 : ℝ) / 2 := by
    rw [show TT 0 1 2 0 = 0 from rfl]; push_cast
    linear_combination (1) * z_0_1_2_0
  have v_0_1_2_1 : Y 0 1 2 1 = (TT 0 1 2 1 : ℝ) / 2 := by
    rw [show TT 0 1 2 1 = 0 from rfl]; push_cast
    linear_combination (1) * z_0_1_2_1
  have v_0_1_2_2 : Y 0 1 2 2 = (TT 0 1 2 2 : ℝ) / 2 := by
    rw [show TT 0 1 2 2 = 0 from rfl]; push_cast
    linear_combination (1) * z_0_1_2_2
  have v_0_2_0_0 : Y 0 2 0 0 = (TT 0 2 0 0 : ℝ) / 2 := by
    rw [show TT 0 2 0 0 = 2 from rfl]; push_cast
    linear_combination (1) * s_2_0_0 + (-1) * z_1_2_0_0 + (-1) * z_2_2_0_0
  have v_0_2_0_1 : Y 0 2 0 1 = (TT 0 2 0 1 : ℝ) / 2 := by
    rw [show TT 0 2 0 1 = 1 from rfl]; push_cast
    linear_combination (1/2) * s_1_0_1 + (1/2) * s_1_1_0 + (-1/2) * s_1_1_1 + (1/2) * s_2_0_1 + (-1/2) * s_2_1_0 + (1/2) * s_2_2_0 + (-1/2) * s_2_2_1 + (-1/2) * l0_1_0_1_2 + (-1/2) * l0_1_1_0_2 + (1/2) * z_0_1_1_1 + (-1/2) * z_0_2_2_0 + (1/2) * z_0_2_2_1 + (-1/2) * l1_1_0_1_1 + (-1/2) * z_1_1_1_0 + (-1/2) * l1_2_0_1_2 + (1/2) * l1_2_1_0_2 + (-1/2) * z_2_1_0_1 + (-1/2) * l2_1_1_0_1 + (-1/2) * z_2_2_0_1 + (1/2) * z_2_2_1_0 + (-1/2) * l2_2_2_0_1
  have v_0_2_0_2 : Y 0 2 0 2 = (TT 0 2 0 2 : ℝ) / 2 := by
    rw [show TT 0 2 0 2 = 2 from rfl]; push_cast
    linear_combination (1) * s_2_0_2 + (-1) * z_1_2_0_2 + (-1) * z_2_2_0_2
  have v_0_2_1_0 : Y 0 2 1 0 = (TT 0 2 1 0 : ℝ) / 2 := by
    rw [show TT 0 2 1 0 = 1 from rfl]; push_cast
    linear_combination (1/2) * s_1_0_1 + (1/2) * s_1_1_0 + (-1/2) * s_1_1_1 + (-1/2) * s_2_0_1 + (1/2) * s_2_1_0 + (-1/2) * s_2_2_0 + (1/2) * s_2_2_1 + (-1/2) * l0_1_0_1_2 + (-1/2) * l0_1_1_0_2 + (1/2) * z_0_1_1_1 + (1/2) * z_0_2_2_0 + (-1/2) * z_0_2_2_1 + (-1/2) * l1_1_0_1_1 + (-1/2) * z_1_1_1_0 + (1/2) * l1_2_0_1_2 + (-1/2) * l1_2_1_0_2 + (-1/2) * z_2_1_0_1 + (-1/2) * l2_1_1_0_1 + (1/2) * z_2_2_0_1 + (-1/2) * z_2_2_1_0 + (1/2) * l2_2_2_0_1
  have v_0_2_1_1 : Y 0 2 1 1 = (TT 0 2 1 1 : ℝ) / 2 := by
    rw [show TT 0 2 1 1 = 1 from rfl]; push_cast
    linear_combination (1/2) * s_1_0_1 + (1/2) * s_1_1_0 + (-1/2) * s_1_1_1 + (-1/2) * s_2_0_1 + (-1/2) * s_2_1_0 + (1) * s_2_1_1 + (1/2) * s_2_2_0 + (-1/2) * s_2_2_1 + (-1/2) * l0_1_0_1_2 + (-1/2) * l0_1_1_0_2 + (1/2) * z_0_1_1_1 + (-1/2) * z_0_2_2_0 + (1/2) * z_0_2_2_1 + (-1/2) * l1_1_0_1_1 + (-1/2) * z_1_1_1_0 + (1/2) * l1_2_0_1_1 + (1/2) * l1_2_1_0_2 + (-1/2) * l1_2_1_1_2 + (-1/2) * z_2_1_0_1 + (-1/2) * l2_1_1_0_1 + (1/2) * z_2_2_0_1 + (1/2) * l2_2_1_0_1 + (-1/2) * z_2_2_1_1 + (-1/2) * l2_2_2_0_1
  have v_0_2_1_2 : Y 0 2 1 2 = (TT 0 2 1 2 : ℝ) / 2 := by
    rw [show TT 0 2 1 2 = 0 from rfl]; push_cast
    linear_combination (1) * z_0_2_1_2
  have v_0_2_2_0 : Y 0 2 2 0 = (TT 0 2 2 0 : ℝ) / 2 := by
    rw [show TT 0 2 2 0 = 0 from rfl]; push_cast
    linear_combination (1) * z_0_2_2_0
  have v_0_2_2_1 : Y 0 2 2 1 = (TT 0 2 2 1 : ℝ) / 2 := by
    rw [show TT 0 2 2 1 = 0 from rfl]; push_cast
    linear_combination (1) * z_0_2_2_1
  have v_0_2_2_2 : Y 0 2 2 2 = (TT 0 2 2 2 : ℝ) / 2 := by
    rw [show TT 0 2 2 2 = 1 from rfl]; push_cast
    linear_combination (-1/2) * s_1_0_1 + (-1/2) * s_1_1_0 + (1/2) * s_1_1_1 + (1/2) * s_2_0_1 + (1/2) * s_2_1_0 + (-1/2) * s_2_2_0 + (-1/2) * s_2_2_1 + (1) * s_2_2_2 + (1/2) * l0_1_0_1_2 + (1/2) * l0_1_1_0_2 + (-1/2) * z_0_1_1_1 + (1/2) * z_0_2_2_0 + (1/2) * z_0_2_2_1 + (1/2) * l1_1_0_1_1 + (1/2) * z_1_1_1_0 + (-1/2) * l1_2_0_1_2 + (-1/2) * l1_2_1_0_2 + (-1) * z_1_2_2_2 + (1/2) * z_2_1_0_1 + (1/2) * l2_1_1_0_1 + (-1/2) * z_2_2_0_1 + (-1/2) * z_2_2_1_0 + (1/2) * l2_2_2_0_2 + (1/2) * l2_2_2_1_2
  have v_1_0_0_0 : Y 1 0 0 0 = (TT 1 0 0 0 : ℝ) / 2 := by
    rw [show TT 1 0 0 0 = 0 from rfl]; push_cast
    linear_combination (1) * z_1_0_0_0
  have v_1_0_0_1 : Y 1 0 0 1 = (TT 1 0 0 1 : ℝ) / 2 := by
    rw [show TT 1 0 0 1 = 0 from rfl]; push_cast
    linear_combination (1) * z_1_0_0_1
  have v_1_0_0_2 : Y 1 0 0 2 = (TT 1 0 0 2 : ℝ) / 2 := by
    rw [show TT 1 0 0 2 = 0 from rfl]; push_cast
    linear_combination (1) * z_1_0_0_2
  have v_1_0_1_0 : Y 1 0 1 0 = (TT 1 0 1 0 : ℝ) / 2 := by
    rw [show TT 1 0 1 0 = 0 from rfl]; push_cast
    linear_combination (1) * z_1_0_1_0
  have v_1_0_1_1 : Y 1 0 1 1 = (TT 1 0 1 1 : ℝ) / 2 := by
    rw [show TT 1 0 1 1 = 0 from rfl]; push_cast
    linear_combination (1) * z_1_0_1_1
  have v_1_0_1_2 : Y 1 0 1 2 = (TT 1 0 1 2 : ℝ) / 2 := by
    rw [show TT 1 0 1 2 = 0 from rfl]; push_cast
    linear_combination (1) * z_1_0_1_2
  have v_1_0_2_0 : Y 1 0 2 0 = (TT 1 0 2 0 : ℝ) / 2 := by
    rw [show TT 1 0 2 0 = 0 from rfl]; push_cast
    linear_combination (1) * z_1_0_2_0
  have v_1_0_2_1 : Y 1 0 2 1 = (TT 1 0 2 1 : ℝ) / 2 := by
    rw [show TT 1 0 2 1 = 0 from rfl]; push_cast
    linear_combination (1) * z_1_0_2_1
  have v_1_0_2_2 : Y 1 0 2 2 = (TT 1 0 2 2 : ℝ) / 2 := by
    rw [show TT 1 0 2 2 = 0 from rfl]; push_cast
    linear_combination (1) * z_1_0_2_2
  have v_1_1_0_0 : Y 1 1 0 0 = (TT 1 1 0 0 : ℝ) / 2 := by
    rw [show TT 1 1 0 0 = 0 from rfl]; push_cast
    linear_combination (1) * z_1_1_0_0
  have v_1_1_0_1 : Y 1 1 0 1 = (TT 1 1 0 1 : ℝ) / 2 := by
    rw [show TT 1 1 0 1 = 1 from rfl]; push_cast
    linear_combination (1/2) * s_1_0_1 + (-1/2) * s_1_1_0 + (1/2) * s_1_1_1 + (-1/2) * s_2_0_1 + (1/2) * s_2_1_0 + (-1/2) * s_2_2_0 + (1/2) * s_2_2_1 + (-1/2) * l0_1_0_1_2 + (1/2) * l0_1_1_0_2 + (-1/2) * z_0_1_1_1 + (1/2) * z_0_2_2_0 + (-1/2) * z_0_2_2_1 + (1/2) * l1_1_0_1_1 + (1/2) * z_1_1_1_0 + (1/2) * l1_2_0_1_2 + (-1/2) * l1_2_1_0_2 + (-1/2) * z_2_1_0_1 + (1/2) * l2_1_1_0_1 + (1/2) * z_2_2_0_1 + (-1/2) * z_2_2_1_0 + (1/2) * l2_2_2_0_1
  have v_1_1_0_2 : Y 1 1 0 2 = (TT 1 1 0 2 : ℝ) / 2 := by
    rw [show TT 1 1 0 2 = 0 from rfl]; push_cast
    linear_combination (1) * z_1_1_0_2
  have v_1_1_1_0 : Y 1 1 1 0 = (TT 1 1 1 0 : ℝ) / 2 := by
    rw [show TT 1 1 1 0 = 0 from rfl]; push_cast
    linear_combination (1) * z_1_1_1_0
  have v_1_1_1_1 : Y 1 1 1 1 = (TT 1 1 1 1 : ℝ) / 2 := by
    rw [show TT 1 1 1 1 = 1 from rfl]; push_cast
    linear_combination (1/2) * s_1_0_1 + (-1/2) * s_1_1_0 + (1/2) * s_1_1_1 + (-1/2) * s_2_0_1 + (1/2) * s_2_1_0 + (-1/2) * s_2_2_0 + (1/2) * s_2_2_1 + (-1/2) * l0_1_0_1_2 + (1/2) * l0_1_1_0_2 + (-1/2) * z_0_1_1_1 + (1/2) * z_0_2_2_0 + (-1/2) * z_0_2_2_1 + (-1/2) * l1_1_0_1_1 + (1/2) * z_1_1_1_0 + (1/2) * l1_2_0_1_2 + (-1/2) * l1_2_1_0_2 + (-1/2) * z_2_1_0_1 + (1/2) * l2_1_1_0_1 + (1/2) * z_2_2_0_1 + (-1/2) * z_2_2_1_0 + (1/2) * l2_2_2_0_1
  have v_1_1_1_2 : Y 1 1 1 2 = (TT 1 1 1 2 : ℝ) / 2 := by
    rw [show TT 1 1 1 2 = 0 from rfl]; push_cast
    linear_combination (1) * z_1_1_1_2
  have v_1_1_2_0 : Y 1 1 2 0 = (TT 1 1 2 0 : ℝ) / 2 := by
    rw [show TT 1 1 2 0 = 2 from rfl]; push_cast
    linear_combination (1) * s_1_2_0 + (-1) * z_0_1_2_0 + (-1) * z_2_1_2_0
  have v_1_1_2_1 : Y 1 1 2 1 = (TT 1 1 2 1 : ℝ) / 2 := by
    rw [show TT 1 1 2 1 = 2 from rfl]; push_cast
    linear_combination (1) * s_1_2_1 + (-1) * z_0_1_2_1 + (-1) * z_2_1_2_1
  have v_1_1_2_2 : Y 1 1 2 2 = (TT 1 1 2 2 : ℝ) / 2 := by
    rw [show TT 1 1 2 2 = 0 from rfl]; push_cast
    linear_combination (1) * z_1_1_2_2
  have v_1_2_0_0 : Y 1 2 0 0 = (TT 1 2 0 0 : ℝ) / 2 := by
    rw [show TT 1 2 0 0 = 0 from rfl]; push_cast
    linear_combination (1) * z_1_2_0_0
  have v_1_2_0_1 : Y 1 2 0 1 = (TT 1 2 0 1 : ℝ) / 2 := by
    rw [show TT 1 2 0 1 = 1 from rfl]; push_cast
    linear_combination (-1/2) * s_1_0_1 + (-1/2) * s_1_1_0 + (1/2) * s_1_1_1 + (1/2) * s_2_0_1 + (1/2) * s_2_1_0 + (-1/2) * s_2_2_0 + (1/2) * s_2_2_1 + (1/2) * l0_1_0_1_2 + (1/2) * l0_1_1_0_2 + (-1/2) * z_0_1_1_1 + (1/2) * z_0_2_2_0 + (-1/2) * z_0_2_2_1 + (1/2) * l1_1_0_1_1 + (1/2) * z_1_1_1_0 + (1/2) * l1_2_0_1_2 + (-1/2) * l1_2_1_0_2 + (1/2) * z_2_1_0_1 + (1/2) * l2_1_1_0_1 + (-1/2) * z_2_2_0_1 + (-1/2) * z_2_2_1_0 + (1/2) * l2_2_2_0_1
  have v_1_2_0_2 : Y 1 2 0 2 = (TT 1 2 0 2 : ℝ) / 2 := by
    rw [show TT 1 2 0 2 = 0 from rfl]; push_cast
    linear_combination (1) * z_1_2_0_2
  have v_1_2_1_0 : Y 1 2 1 0 = (TT 1 2 1 0 : ℝ) / 2 := by
    rw [show TT 1 2 1 0 = 1 from rfl]; push_cast
    linear_combination (-1/2) * s_1_0_1 + (-1/2) * s_1_1_0 + (1/2) * s_1_1_1 + (1/2) * s_2_0_1 + (1/2) * s_2_1_0 + (1/2) * s_2_2_0 + (-1/2) * s_2_2_1 + (1/2) * l0_1_0_1_2 + (1/2) * l0_1_1_0_2 + (-1/2) * z_0_1_1_1 + (-1/2) * z_0_2_2_0 + (1/2) * z_0_2_2_1 + (1/2) * l1_1_0_1_1 + (1/2) * z_1_1_1_0 + (-1/2) * l1_2_0_1_2 + (1/2) * l1_2_1_0_2 + (1/2) * z_2_1_0_1 + (1/2) * l2_1_1_0_1 + (-1/2) * z_2_2_0_1 + (-1/2) * z_2_2_1_0 + (-1/2) * l2_2_2_0_1
  have v_1_2_1_1 : Y 1 2 1 1 = (TT 1 2 1 1 : ℝ) / 2 := by
    rw [show TT 1 2 1 1 = 1 from rfl]; push_cast
    linear_combination (-1/2) * s_1_0_1 + (-1/2) * s_1_1_0 + (1/2) * s_1_1_1 + (1/2) * s_2_0_1 + (1/2) * s_2_1_0 + (-1/2) * s_2_2_0 + (1/2) * s_2_2_1 + (1/2) * l0_1_0_1_2 + (1/2) * l0_1_1_0_2 + (-1/2) * z_0_1_1_1 + (1/2) * z_0_2_2_0 + (-1/2) * z_0_2_2_1 + (1/2) * l1_1_0_1_1 + (1/2) * z_1_1_1_0 + (-1/2) * l1_2_0_1_1 + (-1/2) * l1_2_1_0_2 + (1/2) * l1_2_1_1_2 + (1/2) * z_2_1_0_1 + (1/2) * l2_1_1_0_1 + (-1/2) * z_2_2_0_1 + (-1/2) * z_2_2_1_0 + (1/2) * l2_2_2_0_1
  have v_1_2_1_2 : Y 1 2 1 2 = (TT 1 2 1 2 : ℝ) / 2 := by
    rw [show TT 1 2 1 2 = 0 from rfl]; push_cast
    linear_combination (1) * z_1_2_1_2
  have v_1_2_2_0 : Y 1 2 2 0 = (TT 1 2 2 0 : ℝ) / 2 := by
    rw [show TT 1 2 2 0 = 1 from rfl]; push_cast
    linear_combination (-1/2) * s_1_0_1 + (-1/2) * s_1_1_0 + (1/2) * s_1_1_1 + (1/2) * s_2_0_1 + (1/2) * s_2_1_0 + (1/2) * s_2_2_0 + (-1/2) * s_2_2_1 + (1/2) * l0_1_0_1_2 + (1/2) * l0_1_1_0_2 + (-1/2) * z_0_1_1_1 + (-1/2) * z_0_2_2_0 + (1/2) * z_0_2_2_1 + (1/2) * l1_1_0_1_1 + (1/2) * z_1_1_1_0 + (-1/2) * l1_2_0_1_2 + (-1/2) * l1_2_1_0_2 + (1/2) * z_2_1_0_1 + (1/2) * l2_1_1_0_1 + (-1/2) * z_2_2_0_1 + (-1/2) * z_2_2_1_0 + (-1/2) * l2_2_2_0_1
  have v_1_2_2_1 : Y 1 2 2 1 = (TT 1 2 2 1 : ℝ) / 2 := by
    rw [show TT 1 2 2 1 = 1 from rfl]; push_cast
    linear_combination (-1/2) * s_1_0_1 + (-1/2) * s_1_1_0 + (1/2) * s_1_1_1 + (1/2) * s_2_0_1 + (1/2) * s_2_1_0 + (-1/2) * s_2_2_0 + (1/2) * s_2_2_1 + (1/2) * l0_1_0_1_2 + (1/2) * l0_1_1_0_2 + (-1/2) * z_0_1_1_1 + (1/2) * z_0_2_2_0 + (-1/2) * z_0_2_2_1 + (1/2) * l1_1_0_1_1 + (1/2) * z_1_1_1_0 + (-1/2) * l1_2_0_1_2 + (-1/2) * l1_2_1_0_2 + (1/2) * z_2_1_0_1 + (1/2) * l2_1_1_0_1 + (-1/2) * z_2_2_0_1 + (-1/2) * z_2_2_1_0 + (1/2) * l2_2_2_0_1
  have v_1_2_2_2 : Y 1 2 2 2 = (TT 1 2 2 2 : ℝ) / 2 := by
    rw [show TT 1 2 2 2 = 0 from rfl]; push_cast
    linear_combination (1) * z_1_2_2_2
  have v_2_0_0_0 : Y 2 0 0 0 = (TT 2 0 0 0 : ℝ) / 2 := by
    rw [show TT 2 0 0 0 = 2 from rfl]; push_cast
    linear_combination (1) * s_0_0_0 + (-1) * z_0_0_0_0 + (-1) * z_1_0_0_0
  have v_2_0_0_1 : Y 2 0 0 1 = (TT 2 0 0 1 : ℝ) / 2 := by
    rw [show TT 2 0 0 1 = 2 from rfl]; push_cast
    linear_combination (1) * s_0_0_1 + (-1) * z_0_0_0_1 + (-1) * z_1_0_0_1
  have v_2_0_0_2 : Y 2 0 0 2 = (TT 2 0 0 2 : ℝ) / 2 := by
    rw [show TT 2 0 0 2 = 2 from rfl]; push_cast
    linear_combination (1) * s_0_0_2 + (-1) * z_0_0_0_2 + (-1) * z_1_0_0_2
  have v_2_0_1_0 : Y 2 0 1 0 = (TT 2 0 1 0 : ℝ) / 2 := by
    rw [show TT 2 0 1 0 = 2 from rfl]; push_cast
    linear_combination (1) * s_0_1_0 + (-1) * z_0_0_1_0 + (-1) * z_1_0_1_0
  have v_2_0_1_1 : Y 2 0 1 1 = (TT 2 0 1 1 : ℝ) / 2 := by
    rw [show TT 2 0 1 1 = 2 from rfl]; push_cast
    linear_combination (1) * s_0_1_1 + (-1) * z_0_0_1_1 + (-1) * z_1_0_1_1
  have v_2_0_1_2 : Y 2 0 1 2 = (TT 2 0 1 2 : ℝ) / 2 := by
    rw [show TT 2 0 1 2 = 2 from rfl]; push_cast
    linear_combination (1) * s_0_1_2 + (-1) * z_0_0_1_2 + (-1) * z_1_0_1_2
  have v_2_0_2_0 : Y 2 0 2 0 = (TT 2 0 2 0 : ℝ) / 2 := by
    rw [show TT 2 0 2 0 = 2 from rfl]; push_cast
    linear_combination (1) * s_0_2_0 + (-1) * z_0_0_2_0 + (-1) * z_1_0_2_0
  have v_2_0_2_1 : Y 2 0 2 1 = (TT 2 0 2 1 : ℝ) / 2 := by
    rw [show TT 2 0 2 1 = 2 from rfl]; push_cast
    linear_combination (1) * s_0_2_1 + (-1) * z_0_0_2_1 + (-1) * z_1_0_2_1
  have v_2_0_2_2 : Y 2 0 2 2 = (TT 2 0 2 2 : ℝ) / 2 := by
    rw [show TT 2 0 2 2 = 2 from rfl]; push_cast
    linear_combination (1) * s_0_2_2 + (-1) * z_0_0_2_2 + (-1) * z_1_0_2_2
  have v_2_1_0_0 : Y 2 1 0 0 = (TT 2 1 0 0 : ℝ) / 2 := by
    rw [show TT 2 1 0 0 = 0 from rfl]; push_cast
    linear_combination (1) * z_2_1_0_0
  have v_2_1_0_1 : Y 2 1 0 1 = (TT 2 1 0 1 : ℝ) / 2 := by
    rw [show TT 2 1 0 1 = 0 from rfl]; push_cast
    linear_combination (1) * z_2_1_0_1
  have v_2_1_0_2 : Y 2 1 0 2 = (TT 2 1 0 2 : ℝ) / 2 := by
    rw [show TT 2 1 0 2 = 0 from rfl]; push_cast
    linear_combination (1) * z_2_1_0_2
  have v_2_1_1_0 : Y 2 1 1 0 = (TT 2 1 1 0 : ℝ) / 2 := by
    rw [show TT 2 1 1 0 = 1 from rfl]; push_cast
    linear_combination (-1/2) * s_1_0_1 + (1/2) * s_1_1_0 + (1/2) * s_1_1_1 + (1/2) * s_2_0_1 + (-1/2) * s_2_1_0 + (1/2) * s_2_2_0 + (-1/2) * s_2_2_1 + (1/2) * l0_1_0_1_2 + (-1/2) * l0_1_1_0_2 + (-1/2) * z_0_1_1_1 + (-1/2) * z_0_2_2_0 + (1/2) * z_0_2_2_1 + (1/2) * l1_1_0_1_1 + (-1/2) * z_1_1_1_0 + (-1/2) * l1_2_0_1_2 + (1/2) * l1_2_1_0_2 + (1/2) * z_2_1_0_1 + (1/2) * l2_1_1_0_1 + (-1/2) * z_2_2_0_1 + (1/2) * z_2_2_1_0 + (-1/2) * l2_2_2_0_1
  have v_2_1_1_1 : Y 2 1 1 1 = (TT 2 1 1 1 : ℝ) / 2 := by
    rw [show TT 2 1 1 1 = 1 from rfl]; push_cast
    linear_combination (-1/2) * s_1_0_1 + (1/2) * s_1_1_0 + (1/2) * s_1_1_1 + (1/2) * s_2_0_1 + (-1/2) * s_2_1_0 + (1/2) * s_2_2_0 + (-1/2) * s_2_2_1 + (1/2) * l0_1_0_1_2 + (-1/2) * l0_1_1_0_2 + (-1/2) * z_0_1_1_1 + (-1/2) * z_0_2_2_0 + (1/2) * z_0_2_2_1 + (1/2) * l1_1_0_1_1 + (-1/2) * z_1_1_1_0 + (-1/2) * l1_2_0_1_2 + (1/2) * l1_2_1_0_2 + (1/2) * z_2_1_0_1 + (-1/2) * l2_1_1_0_1 + (-1/2) * z_2_2_0_1 + (1/2) * z_2_2_1_0 + (-1/2) * l2_2_2_0_1
  have v_2_1_1_2 : Y 2 1 1 2 = (TT 2 1 1 2 : ℝ) / 2 := by
    rw [show TT 2 1 1 2 = 2 from rfl]; push_cast
    linear_combination (1) * s_1_1_2 + (-1) * z_0_1_1_2 + (-1) * z_1_1_1_2
  have v_2_1_2_0 : Y 2 1 2 0 = (TT 2 1 2 0 : ℝ) / 2 := by
    rw [show TT 2 1 2 0 = 0 from rfl]; push_cast
    linear_combination (1) * z_2_1_2_0
  have v_2_1_2_1 : Y 2 1 2 1 = (TT 2 1 2 1 : ℝ) / 2 := by
    rw [show TT 2 1 2 1 = 0 from rfl]; push_cast
    linear_combination (1) * z_2_1_2_1
  have v_2_1_2_2 : Y 2 1 2 2 = (TT 2 1 2 2 : ℝ) / 2 := by
    rw [show TT 2 1 2 2 = 2 from rfl]; push_cast
    linear_combination (1) * s_1_2_2 + (-1) * z_0_1_2_2 + (-1) * z_1_1_2_2
  have v_2_2_0_0 : Y 2 2 0 0 = (TT 2 2 0 0 : ℝ) / 2 := by
    rw [show TT 2 2 0 0 = 0 from rfl]; push_cast
    linear_combination (1) * z_2_2_0_0
  have v_2_2_0_1 : Y 2 2 0 1 = (TT 2 2 0 1 : ℝ) / 2 := by
    rw [show TT 2 2 0 1 = 0 from rfl]; push_cast
    linear_combination (1) * z_2_2_0_1
  have v_2_2_0_2 : Y 2 2 0 2 = (TT 2 2 0 2 : ℝ) / 2 := by
    rw [show TT 2 2 0 2 = 0 from rfl]; push_cast
    linear_combination (1) * z_2_2_0_2
  have v_2_2_1_0 : Y 2 2 1 0 = (TT 2 2 1 0 : ℝ) / 2 := by
    rw [show TT 2 2 1 0 = 0 from rfl]; push_cast
    linear_combination (1) * z_2_2_1_0
  have v_2_2_1_1 : Y 2 2 1 1 = (TT 2 2 1 1 : ℝ) / 2 := by
    rw [show TT 2 2 1 1 = 0 from rfl]; push_cast
    linear_combination (1) * z_2_2_1_1
  have v_2_2_1_2 : Y 2 2 1 2 = (TT 2 2 1 2 : ℝ) / 2 := by
    rw [show TT 2 2 1 2 = 2 from rfl]; push_cast
    linear_combination (1) * s_2_1_2 + (-1) * z_0_2_1_2 + (-1) * z_1_2_1_2
  have v_2_2_2_0 : Y 2 2 2 0 = (TT 2 2 2 0 : ℝ) / 2 := by
    rw [show TT 2 2 2 0 = 1 from rfl]; push_cast
    linear_combination (1/2) * s_1_0_1 + (1/2) * s_1_1_0 + (-1/2) * s_1_1_1 + (-1/2) * s_2_0_1 + (-1/2) * s_2_1_0 + (1/2) * s_2_2_0 + (1/2) * s_2_2_1 + (-1/2) * l0_1_0_1_2 + (-1/2) * l0_1_1_0_2 + (1/2) * z_0_1_1_1 + (-1/2) * z_0_2_2_0 + (-1/2) * z_0_2_2_1 + (-1/2) * l1_1_0_1_1 + (-1/2) * z_1_1_1_0 + (1/2) * l1_2_0_1_2 + (1/2) * l1_2_1_0_2 + (-1/2) * z_2_1_0_1 + (-1/2) * l2_1_1_0_1 + (1/2) * z_2_2_0_1 + (1/2) * z_2_2_1_0 + (1/2) * l2_2_2_0_1
  have v_2_2_2_1 : Y 2 2 2 1 = (TT 2 2 2 1 : ℝ) / 2 := by
    rw [show TT 2 2 2 1 = 1 from rfl]; push_cast
    linear_combination (1/2) * s_1_0_1 + (1/2) * s_1_1_0 + (-1/2) * s_1_1_1 + (-1/2) * s_2_0_1 + (-1/2) * s_2_1_0 + (1/2) * s_2_2_0 + (1/2) * s_2_2_1 + (-1/2) * l0_1_0_1_2 + (-1/2) * l0_1_1_0_2 + (1/2) * z_0_1_1_1 + (-1/2) * z_0_2_2_0 + (-1/2) * z_0_2_2_1 + (-1/2) * l1_1_0_1_1 + (-1/2) * z_1_1_1_0 + (1/2) * l1_2_0_1_2 + (1/2) * l1_2_1_0_2 + (-1/2) * z_2_1_0_1 + (-1/2) * l2_1_1_0_1 + (1/2) * z_2_2_0_1 + (1/2) * z_2_2_1_0 + (-1/2) * l2_2_2_0_1
  have v_2_2_2_2 : Y 2 2 2 2 = (TT 2 2 2 2 : ℝ) / 2 := by
    rw [show TT 2 2 2 2 = 1 from rfl]; push_cast
    linear_combination (1/2) * s_1_0_1 + (1/2) * s_1_1_0 + (-1/2) * s_1_1_1 + (-1/2) * s_2_0_1 + (-1/2) * s_2_1_0 + (1/2) * s_2_2_0 + (1/2) * s_2_2_1 + (-1/2) * l0_1_0_1_2 + (-1/2) * l0_1_1_0_2 + (1/2) * z_0_1_1_1 + (-1/2) * z_0_2_2_0 + (-1/2) * z_0_2_2_1 + (-1/2) * l1_1_0_1_1 + (-1/2) * z_1_1_1_0 + (1/2) * l1_2_0_1_2 + (1/2) * l1_2_1_0_2 + (-1/2) * z_2_1_0_1 + (-1/2) * l2_1_1_0_1 + (1/2) * z_2_2_0_1 + (1/2) * z_2_2_1_0 + (-1/2) * l2_2_2_0_2 + (-1/2) * l2_2_2_1_2
  intro i a b c hi ha hb hc
  interval_cases i <;> interval_cases a <;> interval_cases b <;> interval_cases c <;> assumption

end InterdepComplexity.P48
end

-- ===== Solutions/P48/Rule.lean =====
section
set_option autoImplicit false

namespace InterdepComplexity.P48
open Finset

/-- the extended table on clipped coordinates `a, b, c ∈ {0,1,2,3}` (`3` means "at least 3") -/
def XF (i a b c : ℕ) : ℕ :=
  if a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 then TT i a b c
  else if a = 3 then (if i = 0 then 2 else 0)
  else if b = 3 then (if i = 1 then 2 else 0)
  else (if i = 2 then 2 else 0)

def XN (i a b c : ℕ) : ℕ := XF i (min a 3) (min b 3) (min c 3)

theorem XF_sum : ∀ a b c : Fin 4, XF 0 a b c + XF 1 a b c + XF 2 a b c = 2 := by decide
theorem XF_mono0 : ∀ a a' b c : Fin 4, a ≤ a' → XF 0 a b c ≤ XF 0 a' b c := by decide
theorem XF_mono1 : ∀ a b b' c : Fin 4, b ≤ b' → XF 1 a b c ≤ XF 1 a b' c := by decide
theorem XF_mono2 : ∀ a b c c' : Fin 4, c ≤ c' → XF 2 a b c ≤ XF 2 a b c' := by decide
theorem XF_det : ∀ a b c : Fin 4, ¬ (a.val ≤ 2 ∧ b.val ≤ 2 ∧ c.val ≤ 2) →
    ∃ j : Fin 3, ∀ i : Fin 3, i ≠ j → XF i a b c = 0 := by decide

theorem XN_sum (a b c : ℕ) : XN 0 a b c + XN 1 a b c + XN 2 a b c = 2 :=
  XF_sum ⟨min a 3, by omega⟩ ⟨min b 3, by omega⟩ ⟨min c 3, by omega⟩

theorem XN_mono0 {a a' : ℕ} (b c : ℕ) (h : a ≤ a') : XN 0 a b c ≤ XN 0 a' b c :=
  XF_mono0 ⟨min a 3, by omega⟩ ⟨min a' 3, by omega⟩ ⟨min b 3, by omega⟩ ⟨min c 3, by omega⟩
    (by rw [Fin.mk_le_mk]; omega)

theorem XN_mono1 (a : ℕ) {b b' : ℕ} (c : ℕ) (h : b ≤ b') : XN 1 a b c ≤ XN 1 a b' c :=
  XF_mono1 ⟨min a 3, by omega⟩ ⟨min b 3, by omega⟩ ⟨min b' 3, by omega⟩ ⟨min c 3, by omega⟩
    (by rw [Fin.mk_le_mk]; omega)

theorem XN_mono2 (a b : ℕ) {c c' : ℕ} (h : c ≤ c') : XN 2 a b c ≤ XN 2 a b c' :=
  XF_mono2 ⟨min a 3, by omega⟩ ⟨min b 3, by omega⟩ ⟨min c 3, by omega⟩ ⟨min c' 3, by omega⟩
    (by rw [Fin.mk_le_mk]; omega)

theorem XN_cube {i a b c : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) : XN i a b c = TT i a b c := by
  unfold XN XF
  rw [min_eq_left (by omega : a ≤ 3), min_eq_left (by omega : b ≤ 3), min_eq_left (by omega : c ≤ 3),
    if_pos ⟨ha, hb, hc⟩]

theorem XN_det {a b c : ℕ} (h : ¬ (a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2)) :
    ∃ j : Fin 3, ∀ i : Fin 3, i ≠ j → XN i a b c = 0 := by
  obtain ⟨j, hj⟩ := XF_det ⟨min a 3, by omega⟩ ⟨min b 3, by omega⟩ ⟨min c 3, by omega⟩
    (by simp only; omega)
  exact ⟨j, fun i hi => hj i hi⟩

variable {m l : ℕ}

/-- the allocation rule: the base vertex on `{0,1,2}³` for agents `0,1,2`, deterministic
elsewhere, and `0` for agents `≥ 3` -/
noncomputable def xv : AllocRule (m + 3) (l + 3) := fun i s =>
  if i.val ≤ 2 then (XN i.val (s 0).val (s 1).val (s 2).val : ℝ) / 2 else 0

theorem xv_nonneg (i : Fin (m + 3)) (s : Profile (m + 3) (l + 3)) : 0 ≤ xv i s := by
  unfold xv; split_ifs <;> positivity

theorem xv_big {i : Fin (m + 3)} (h : 2 < i.val) (s : Profile (m + 3) (l + 3)) : xv i s = 0 := by
  unfold xv; rw [if_neg (by omega)]

theorem sum_three (f : Fin (m + 3) → ℝ) (h : ∀ i : Fin (m + 3), 2 < i.val → f i = 0) :
    ∑ i, f i = f 0 + f 1 + f 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  rw [Finset.sum_eq_zero fun i _ => h _ (by simp [Fin.val_succ])]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, add_zero, add_assoc]

theorem val0 : ((0 : Fin (m + 3)) : ℕ) = 0 := rfl
theorem val1 : ((1 : Fin (m + 3)) : ℕ) = 1 := by simp
theorem val2 : ((2 : Fin (m + 3)) : ℕ) = 2 := by simp

theorem xv_sum (s : Profile (m + 3) (l + 3)) : ∑ i, xv i s = 1 := by
  rw [sum_three _ fun i h => xv_big h s]
  unfold xv
  rw [val0, val1, val2, if_pos (by norm_num), if_pos (by norm_num), if_pos (by norm_num)]
  have h := XN_sum (s 0).val (s 1).val (s 2).val
  have : (XN 0 (s 0).val (s 1).val (s 2).val : ℝ) + XN 1 (s 0).val (s 1).val (s 2).val +
      XN 2 (s 0).val (s 1).val (s 2).val = 2 := by exact_mod_cast h
  linarith

theorem join_eq_update {n k : ℕ} (i : Fin n) (t : Fin k) (p : Profile n k) :
    join i t (others p i) = Function.update p i t := by
  funext j
  by_cases h : j = i
  · subst h; simp [join]
  · simp [join, others, h]

theorem join_ne' {n k : ℕ} (i : Fin n) (t : Fin k) (r : Others n k i) (j : Fin n) (h : j ≠ i) :
    join i t r j = r ⟨j, h⟩ := by simp [join, h]

theorem join_self'' {n k : ℕ} (i : Fin n) (t : Fin k) (r : Others n k i) : join i t r i = t := by
  simp [join]

theorem fin3 (i : Fin (m + 3)) (h : i.val ≤ 2) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with e | e | e
  · left; exact Fin.ext (by rw [e, val0])
  · right; left; exact Fin.ext (by rw [e, val1])
  · right; right; exact Fin.ext (by rw [e, val2])

theorem ne01 : (0 : Fin (m + 3)) ≠ 1 := fun h => by
  have := congrArg Fin.val h; rw [val0, val1] at this; omega
theorem ne02 : (0 : Fin (m + 3)) ≠ 2 := fun h => by
  have := congrArg Fin.val h; rw [val0, val2] at this; omega
theorem ne12 : (1 : Fin (m + 3)) ≠ 2 := fun h => by
  have := congrArg Fin.val h; rw [val1, val2] at this; omega

theorem xv_mem : xv ∈ truthfulPolytope (increasingOrders (m + 3) (l + 3)) := by
  refine ⟨xv_nonneg, xv_sum, fun i r t t' h => ?_⟩
  have htt : t.val ≤ t'.val := le_of_lt h
  by_cases hi : i.val ≤ 2
  · have e : ∀ j, j ≠ i → join i t r j = join i t' r j := fun j hj => by
      rw [join_ne' _ _ _ _ hj, join_ne' _ _ _ _ hj]
    unfold xv
    rw [if_pos hi, if_pos hi]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    norm_cast
    rcases fin3 i hi with rfl | rfl | rfl
    · rw [e 1 ne01.symm, e 2 ne02.symm, join_self'', join_self'', val0]
      exact XN_mono0 _ _ htt
    · rw [e 0 ne01, e 2 ne12.symm, join_self'', join_self'', val1]
      exact XN_mono1 _ _ htt
    · rw [e 0 ne02, e 1 ne12, join_self'', join_self'', val2]
      exact XN_mono2 _ _ htt
  · rw [xv_big (by omega), xv_big (by omega)]

end InterdepComplexity.P48
end

-- ===== Solutions/P48/Rigid.lean =====
section
set_option autoImplicit false

namespace InterdepComplexity.P48
open Finset

variable {m l : ℕ}

/-- the profile with signals `a, b, c` (clipped to `{0,1,2}`) for agents `0, 1, 2` -/
def pr (s : Profile (m + 3) (l + 3)) (a b c : ℕ) : Profile (m + 3) (l + 3) := fun j =>
  if j = 0 then ⟨min a 2, by omega⟩ else if j = 1 then ⟨min b 2, by omega⟩
  else if j = 2 then ⟨min c 2, by omega⟩ else s j

def idx (i : ℕ) : Fin (m + 3) := ⟨min i 2, by omega⟩

theorem pr0 (s : Profile (m + 3) (l + 3)) (a b c : ℕ) : ((pr s a b c 0 : Fin (l + 3)) : ℕ) = min a 2 := by
  simp [pr]
theorem pr1 (s : Profile (m + 3) (l + 3)) (a b c : ℕ) : ((pr s a b c 1 : Fin (l + 3)) : ℕ) = min b 2 := by
  simp [pr, ne01.symm]
theorem pr2 (s : Profile (m + 3) (l + 3)) (a b c : ℕ) : ((pr s a b c 2 : Fin (l + 3)) : ℕ) = min c 2 := by
  simp [pr, ne02.symm, ne12.symm]

theorem pr_upd0 (s : Profile (m + 3) (l + 3)) (a a' b c : ℕ) :
    pr s a' b c = Function.update (pr s a b c) 0 (pr s a' b c 0) := by
  funext j
  by_cases h : j = 0
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [pr, h]

theorem pr_upd1 (s : Profile (m + 3) (l + 3)) (a b b' c : ℕ) :
    pr s a b' c = Function.update (pr s a b c) 1 (pr s a b' c 1) := by
  funext j
  by_cases h : j = 1
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [pr, h]

theorem pr_upd2 (s : Profile (m + 3) (l + 3)) (a b c c' : ℕ) :
    pr s a b c' = Function.update (pr s a b c) 2 (pr s a b c' 2) := by
  funext j
  by_cases h : j = 2
  · subst h; simp
  · rw [Function.update_of_ne h]; simp [pr, h]

theorem pr_self (s : Profile (m + 3) (l + 3)) (h : (s 0).val ≤ 2 ∧ (s 1).val ≤ 2 ∧ (s 2).val ≤ 2) :
    pr s (s 0) (s 1) (s 2) = s := by
  funext j
  unfold pr
  split_ifs with h0 h1 h2
  · subst h0; exact Fin.ext (by simp; omega)
  · subst h1; exact Fin.ext (by simp; omega)
  · subst h2; exact Fin.ext (by simp; omega)
  · rfl

theorem idx_val (i : Fin (m + 3)) (h : i.val ≤ 2) : idx (m := m) i.val = i := Fin.ext (by simp [idx]; omega)
theorem idx0 : idx (m := m) 0 = 0 := Fin.ext (by simp [idx])
theorem idx1 : idx (m := m) 1 = 1 := Fin.ext (by simp [idx, val1])
theorem idx2 : idx (m := m) 2 = 2 := Fin.ext (by rw [val2]; rfl)

theorem xv_pr (s : Profile (m + 3) (l + 3)) {i a b c : ℕ} (hi : i ≤ 2) (ha : a ≤ 2) (hb : b ≤ 2)
    (hc : c ≤ 2) : xv (idx i) (pr s a b c) = (TT i a b c : ℝ) / 2 := by
  unfold xv
  have e : (idx (m := m) i).val = i := by simp [idx]; omega
  rw [e, if_pos hi, pr0, pr1, pr2, min_eq_left ha, min_eq_left hb, min_eq_left hc, XN_cube ha hb hc]

section rigid
variable {y z : AllocRule (m + 3) (l + 3)}
  (hy : y ∈ truthfulPolytope (increasingOrders (m + 3) (l + 3)))
  (hz : z ∈ truthfulPolytope (increasingOrders (m + 3) (l + 3)))
  {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a • y + b • z = xv)
include hy hz ha hb h

theorem pt (i : Fin (m + 3)) (s : Profile (m + 3) (l + 3)) : a * y i s + b * z i s = xv i s := by
  have := congrFun (congrFun h i) s
  simpa using this

theorem Zr {i : Fin (m + 3)} {s : Profile (m + 3) (l + 3)} (hx : xv i s = 0) : y i s = 0 := by
  have e := pt hy hz ha hb h i s
  have h1 := hy.1 i s
  have h2 := mul_nonneg hb.le (hz.1 i s)
  by_contra hne
  have := mul_pos ha (lt_of_le_of_ne h1 (Ne.symm hne))
  linarith

theorem Er (i : Fin (m + 3)) (p : Profile (m + 3) (l + 3)) (t t' : Fin (l + 3)) (htt : t < t')
    (hx : xv i (Function.update p i t) = xv i (Function.update p i t')) :
    y i (Function.update p i t) = y i (Function.update p i t') := by
  have my := hy.2.2 i (others p i) t t' htt
  have mz := hz.2.2 i (others p i) t t' htt
  rw [join_eq_update, join_eq_update] at my mz
  have e1 := pt hy hz ha hb h i (Function.update p i t)
  have e2 := pt hy hz ha hb h i (Function.update p i t')
  by_contra hne
  have := mul_pos ha (sub_pos.2 (lt_of_le_of_ne my hne))
  have := mul_nonneg hb.le (sub_nonneg.2 mz)
  nlinarith

theorem Dr (s : Profile (m + 3) (l + 3)) (j : Fin (m + 3)) (hj : ∀ i, i ≠ j → xv i s = 0)
    (i : Fin (m + 3)) : y i s = xv i s := by
  have hy0 : ∀ i, i ≠ j → y i s = 0 := fun i hi => Zr hy hz ha hb h (hj i hi)
  have sy : ∑ i, y i s = y j s := Finset.sum_eq_single j (fun i _ hi => hy0 i hi) (by simp)
  have sx : ∑ i, xv i s = xv j s := Finset.sum_eq_single j (fun i _ hi => hj i hi) (by simp)
  rw [hy.2.1 s] at sy; rw [xv_sum s] at sx
  by_cases hij : i = j
  · subst hij; rw [← sy, ← sx]
  · rw [hy0 i hij, hj i hij]

theorem cube_rigid (s : Profile (m + 3) (l + 3)) :
    ∀ i a' b' c', i ≤ 2 → a' ≤ 2 → b' ≤ 2 → c' ≤ 2 →
      y (idx i) (pr s a' b' c') = (TT i a' b' c' : ℝ) / 2 := by
  apply core (fun i a' b' c' => y (idx i) (pr s a' b' c'))
  · intro a' b' c' _ _ _
    rw [idx0, idx1, idx2, ← sum_three (fun i => y i (pr s a' b' c'))
      (fun i hi => Zr hy hz ha hb h (xv_big hi _)), hy.2.1]
  · intro i a' b' c' hi ha' hb' hc' hT
    exact Zr hy hz ha hb h (by rw [xv_pr s hi ha' hb' hc', hT]; simp)
  · intro a1 a2 b' c' hlt h2 hb' hc' hT
    rw [idx0]
    have hp := pr_upd0 s a1 a2 b' c'
    have hq : pr s a1 b' c' = Function.update (pr s a1 b' c') 0 (pr s a1 b' c' 0) := by simp
    have hv : xv (idx 0) (pr s a1 b' c') = xv (idx 0) (pr s a2 b' c') := by
      rw [xv_pr s (by norm_num) (by omega) hb' hc', xv_pr s (by norm_num) h2 hb' hc', hT]
    rw [idx0] at hv
    have key := Er hy hz ha hb h 0 (pr s a1 b' c') (pr s a1 b' c' 0) (pr s a2 b' c' 0)
      (by rw [Fin.lt_iff_val_lt_val, pr0, pr0]; omega)
      (by rw [Function.update_eq_self, ← hp]; exact hv)
    rw [Function.update_eq_self, ← hp] at key
    exact key
  · intro a' b1 b2 c' hlt ha' h2 hc' hT
    rw [idx1]
    have hp := pr_upd1 s a' b1 b2 c'
    have hq : pr s a' b1 c' = Function.update (pr s a' b1 c') 1 (pr s a' b1 c' 1) := by simp
    have hv : xv (idx 1) (pr s a' b1 c') = xv (idx 1) (pr s a' b2 c') := by
      rw [xv_pr s (by norm_num) ha' (by omega) hc', xv_pr s (by norm_num) ha' h2 hc', hT]
    rw [idx1] at hv
    have key := Er hy hz ha hb h 1 (pr s a' b1 c') (pr s a' b1 c' 1) (pr s a' b2 c' 1)
      (by rw [Fin.lt_iff_val_lt_val, pr1, pr1]; omega)
      (by rw [Function.update_eq_self, ← hp]; exact hv)
    rw [Function.update_eq_self, ← hp] at key
    exact key
  · intro a' b' c1 c2 hlt ha' hb' h2 hT
    rw [idx2]
    have hp := pr_upd2 s a' b' c1 c2
    have hq : pr s a' b' c1 = Function.update (pr s a' b' c1) 2 (pr s a' b' c1 2) := by simp
    have hv : xv (idx 2) (pr s a' b' c1) = xv (idx 2) (pr s a' b' c2) := by
      rw [xv_pr s (by norm_num) ha' hb' (by omega), xv_pr s (by norm_num) ha' hb' h2, hT]
    rw [idx2] at hv
    have key := Er hy hz ha hb h 2 (pr s a' b' c1) (pr s a' b' c1 2) (pr s a' b' c2 2)
      (by rw [Fin.lt_iff_val_lt_val, pr2, pr2]; omega)
      (by rw [Function.update_eq_self, ← hp]; exact hv)
    rw [Function.update_eq_self, ← hp] at key
    exact key

theorem rigid : y = xv := by
  funext i s
  by_cases hi : i.val ≤ 2
  · by_cases hc : (s 0).val ≤ 2 ∧ (s 1).val ≤ 2 ∧ (s 2).val ≤ 2
    · have e1 := cube_rigid hy hz ha hb h s i.val (s 0) (s 1) (s 2) hi hc.1 hc.2.1 hc.2.2
      have e2 := xv_pr s hi hc.1 hc.2.1 hc.2.2
      rw [pr_self s hc, idx_val i hi] at e1 e2
      rw [e1, e2]
    · obtain ⟨j, hj⟩ := XN_det hc
      apply Dr hy hz ha hb h s (idx j.val)
      intro i' hi'
      by_cases hi2 : i'.val ≤ 2
      · unfold xv
        rw [if_pos hi2]
        have hne : (⟨i'.val, by omega⟩ : Fin 3) ≠ j := by
          intro e; apply hi'; rw [← e]; exact Fin.ext (by simp [idx]; omega)
        have := hj _ hne
        simp only at this
        rw [this]; simp
      · exact xv_big (by omega) s
  · rw [xv_big (by omega), Zr hy hz ha hb h (xv_big (by omega) s)]

end rigid

theorem xv_extreme : xv ∈ (truthfulPolytope (increasingOrders (m + 3) (l + 3))).extremePoints ℝ := by
  refine mem_extremePoints.2 ⟨xv_mem, fun y hy z hz hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, h⟩ := hseg
  refine ⟨rigid hy hz ha hb h, ?_⟩
  exact rigid hz hy hb ha (by rw [add_comm (b • z) (a • y)]; exact h)

theorem xv_frac : xv (0 : Fin (m + 3)) (pr (l := l) (fun _ => 0) 1 0 1) = 1 / 2 := by
  have := xv_pr (m := m) (l := l) (fun _ => 0) (i := 0) (a := 1) (b := 0) (c := 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [idx0, show TT 0 1 0 1 = 1 from rfl] at this
  rw [this]; norm_num

end InterdepComplexity.P48
end

-- ===== Solutions/P48/Final.lean =====
section
set_option autoImplicit false

open InterdepComplexity InterdepComplexity.P48 in
theorem solution (n k : ℕ) (hn : 3 ≤ n) (hk : 3 ≤ k) :
    ∃ x ∈ Set.extremePoints ℝ (truthfulPolytope (increasingOrders n k)),
      ∃ (i : Fin n) (s : Profile n k), ∀ z : ℤ, x i s ≠ z := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 3 := ⟨k - 3, by omega⟩
  refine ⟨xv, xv_extreme, 0, pr (fun _ => 0) 1 0 1, fun z hz => ?_⟩
  rw [xv_frac] at hz
  have h2 : ((2 * z : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h3 : (2 * z : ℤ) = 1 := by exact_mod_cast h2
  omega
end
