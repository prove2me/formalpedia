-- Prove2me | Theorems.hex_1c.hex_9e.Thm_Young_Hybrid_family_spaced
-- name    : Young.Hybrid.family_spaced
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:34:57.694706+00:00
-- url     : https://prove2.me/theorems/1c9ef0a0-8bbc-5097-86f6-c55d782822f4
-- title:
--   Spacing of the points b/q - s/k
-- statement:
--   The points $b/q - s/k$ are $1/(Q^2k)$-separated modulo $1$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Discrete`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b9d9c892bce11f252b6192f50257446213319f31/Young/Young/Hybrid/Discrete.lean#L46-L113

import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Mathlib

open Finset ElliottHalberstam
open Young
open Young.Hybrid

theorem Young.Hybrid.family_spaced {Q k : ℕ} (hk : 1 ≤ k) :
    ∀ p ∈ familyIndex Q k, ∀ p' ∈ familyIndex Q k, p ≠ p' →
      1 / ((Q : ℝ) ^ 2 * k) ≤ distInt (familyPoint k p - familyPoint k p') := by sorry
