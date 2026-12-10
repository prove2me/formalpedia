-- Prove2me | Theorems.hex_2b.hex_b6.Thm_CardinCollinsNagatsu2026_H_words
-- name    : CardinCollinsNagatsu2026.H_words
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:28:23.280739+00:00
-- url     : https://prove2.me/theorems/2bb621d4-1bd1-57c4-958a-caf13a0be200
-- title:
--   Word expansion of H_N
-- statement:
--   If an ordered set partition of {0,...,Q-1} has base block of size b_0 and centered blocks of sizes b_t >= 1, and Q <= N, then H_N(b_0; b_1,...,b_s) = sum_{g >= 0} |M°(D,g)| N^{-Q-g}, where M°(D,g) counts weakly monotone transposition words of length g crossing every centered block.
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 3, Theorem (Word expansion of H_N, label thm:H-words)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem H_words (N : ℕ) (b0 : ℕ) {s Q : ℕ} (b : Fin s → ℕ) (hb : ∀ t, 1 ≤ b t)
    (lab : Fin Q → Option (Fin s))
    (h0 : (univ.filter (fun x => lab x = none)).card = b0)
    (hbt : ∀ t, (univ.filter (fun x => lab x = some t)).card = b t) (hQN : Q ≤ N) :
    HasSum (fun g : ℕ => ((crossingWords Q g s lab).card : ℝ) * ((N : ℝ) ^ (Q + g))⁻¹)
      (Hfun N b0 b) := by sorry

end CardinCollinsNagatsu2026
