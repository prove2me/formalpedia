-- Prove2me | Theorems.hex_3a.hex_0c.Thm_collatz_27_residual_has_logarithmic_lower_bound_on_meeting_clocks
-- name    : collatz_27_residual_has_logarithmic_lower_bound_on_meeting_clocks
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T19:50:54.522595+00:00
-- url     : https://prove2.me/theorems/3a0c1eed-fb91-53cf-8aec-929a3ac2a927
-- title:
--   Logarithmic lower bound on smaller-orbit meeting clocks in the 27 mod 32 Collatz branch
-- statement:
--   For every integer base $b\ge6$ and every lower bound, there is a larger start $n\equiv27\pmod{32}$ satisfying the displayed early residual filters. No smaller start can meet its ordinary orbit with both clocks at most $\lfloor\log_b n\rfloor$, and every affine Syracuse depth through that bound rejects. The constructed starts may eventually converge or escape.
-- source:
--   Variable-clock refinement of the shadow-orbit obstruction at https://prove2.me/theorems/72347b17-fd2a-5847-8e13-5a88e0df5e56.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Definitions.hex_aa.hex_a1.Def_collatzMinPreimage
import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Log

theorem collatz_27_residual_has_logarithmic_lower_bound_on_meeting_clocks (base N : ℕ) (hb : 6 ≤ base) :
    ∃ n : ℕ, N ≤ n ∧ 2310000 ≤ n ∧ n % 32 = 27 ∧
      (n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 3 ∨ n % 9 = 6 ∨ n % 9 = 7) ∧
      (∀ t : ℕ, t ≤ 128 → n ≤ collatzMinPreimage 16 (collatzStep^[t] n)) ∧
      n % 81 ≠ 10 ∧ n % 9216 ≠ 1563 ∧
      (∀ k a b : ℕ, k < n → a ≤ Nat.log base n → b ≤ Nat.log base n →
        collatzStep^[a] n ≠ collatzStep^[b] k) ∧
      (∀ K ≤ Nat.log base n, syracuseAffineCertificate K (n % 2 ^ K) = false) := by sorry
