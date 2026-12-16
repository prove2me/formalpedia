-- Prove2me | Theorems.hex_3e.hex_d4.Thm_Gabric2026_rall_ge_factorial
-- name    : Gabric2026.rall_ge_factorial
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T20:04:30.346483+00:00
-- url     : https://prove2.me/theorems/3ed413c9-9742-591b-9581-73f826893228
-- title:
--   Section 3.3: R^all_k(n) >= k! for k <= n
-- statement:
--   For 2 <= k <= n there are at least k! rich words of length n over k letters that use every letter.
-- source:
--   D. Gabric, Enumeration of rich words, arXiv:2612.24754 (2026), Section 3.3

import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs
import Mathlib

namespace Gabric2026


theorem rall_ge_factorial (k n : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n) : k.factorial ≤ Rall k n := by
  sorry

end Gabric2026
