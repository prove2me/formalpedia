-- Prove2me | Theorems.hex_13.hex_54.Thm_Ilic2026_counterexample_theorem
-- name    : Ilic2026.counterexample_theorem
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:02:06.768552+00:00
-- url     : https://prove2.me/theorems/1354c768-19c9-5f13-9360-2659d7270cf6
-- title:
--   Theorem 1.5 (Ilić): claw-free counterexamples; Zhang and Wu's Conjectures 4 and 3 are false
-- statement:
--   For positive integers $s,k$ with $1/\sqrt s+1/\sqrt k\le1/12$, $G_{s,k}$ is connected, claw-free, of order $7sk$ and $R(G_{s,k})<7sk/4$; consequently Conjecture 4 ($R(G)>n/4$ for connected claw-free graphs of order $n\ge2$) and Conjecture 3 ($R(G)\ge f(n)$ for the same class) are false.
-- source:
--   A. Ilic, A sharp lower bound for line graphs and counterexamples to two claw-free Randic conjectures, arXiv:2612.04870v1 (2026), Theorem 1.5

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

namespace Ilic2026

open SimpleGraph

theorem counterexample_theorem :
    (∀ s k : ℕ, 1 ≤ s → 1 ≤ k → 1 / Real.sqrt s + 1 / Real.sqrt k ≤ 1 / 12 →
      (Gsk s k).Connected ∧ IsClawFree (Gsk s k) ∧ Nat.card (GV s k (3 * k)) = 7 * s * k ∧
        randic (Gsk s k) < 7 * (s * k : ℝ) / 4) ∧
    ¬ ZhangWuConj4 ∧ ¬ ZhangWuConj3 := by sorry

end Ilic2026
