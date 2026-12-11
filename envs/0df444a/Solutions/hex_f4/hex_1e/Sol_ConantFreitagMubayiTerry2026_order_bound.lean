-- Prove2me | solution 1 for ConantFreitagMubayiTerry2026.order_bound
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:08:07.899612+00:00
-- url     : https://prove2.me/submissions/f1530838-bd33-4277-81f0-9deaaa3abb31

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

theorem order_bound' {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ n * (n - 1)) :
    2 ^ (3 ^ (n + t - 1)) ≤ 2 ^ (3 ^ (n ^ 2 - 1)) := by
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.pow_le_pow_right (by norm_num)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : (m + 1) ^ 2 = (m + 1) + (m + 1) * m := by ring
  simp only [Nat.add_sub_cancel] at ht
  omega

end ConantFreitagMubayiTerry2026

open ConantFreitagMubayiTerry2026
open scoped BigOperators

theorem solution {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ n * (n - 1)) :
    2 ^ (3 ^ (n + t - 1)) ≤ 2 ^ (3 ^ (n ^ 2 - 1)) :=
  order_bound' hn ht
