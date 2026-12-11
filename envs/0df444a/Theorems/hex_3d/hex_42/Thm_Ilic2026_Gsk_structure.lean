-- Prove2me | Theorems.hex_3d.hex_42.Thm_Ilic2026_Gsk_structure
-- name    : Ilic2026.Gsk_structure
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:01:17.446514+00:00
-- url     : https://prove2.me/theorems/3d420287-79f7-5214-b239-70ef31b78247
-- title:
--   Lemma 3.2: $G_{s,k}$ is connected, claw-free, of order $7sk$, with degrees $sk-1+3k$, $4k$, $1$
-- statement:
--   For $s,k\ge1$, $G_{s,k}$ is connected and claw-free, has $7sk$ vertices, its core vertices have degree $sk-1+3k$, its clique vertices degree $4k$ and its pendant vertices degree 1.
-- source:
--   A. Ilic, A sharp lower bound for line graphs and counterexamples to two claw-free Randic conjectures, arXiv:2612.04870v1 (2026), Lemma 3.2

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

namespace Ilic2026

open SimpleGraph

theorem Gsk_structure (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    (Gsk s k).Connected ∧ IsClawFree (Gsk s k) ∧ Nat.card (GV s k (3 * k)) = 7 * s * k ∧
    (∀ c, dg (Gsk s k) (.inl c) = (s * k : ℝ) - 1 + 3 * k) ∧
    (∀ b, dg (Gsk s k) (.inr (.inl b)) = 4 * (k : ℝ)) ∧
    (∀ p, dg (Gsk s k) (.inr (.inr p)) = 1) := by sorry

end Ilic2026
