-- Prove2me | Theorems.hex_19.hex_25.Thm_Ilic2026_Gsk_other_indices
-- name    : Ilic2026.Gsk_other_indices
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T20:02:56.89719+00:00
-- url     : https://prove2.me/theorems/192572ce-031b-5831-b273-bc0429d157be
-- title:
--   Remark 3.4(b): $H(G_{s,k})$ and $R'(G_{s,k})$ are also below $7sk/4$
-- statement:
--   Under the hypothesis of Theorem 1.5, $H(G_{s,k})<7sk/4$ and $R'(G_{s,k})<7sk/4$.
-- source:
--   A. Ilic, A sharp lower bound for line graphs and counterexamples to two claw-free Randic conjectures, arXiv:2612.04870v1 (2026), Remark 3.4(b), last sentence

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib

namespace Ilic2026

open SimpleGraph

theorem Gsk_other_indices (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k)
    (h : 1 / Real.sqrt s + 1 / Real.sqrt k ≤ 1 / 12) :
    harmonic (Gsk s k) < 7 * (s * k : ℝ) / 4 ∧ modRandic (Gsk s k) < 7 * (s * k : ℝ) / 4 := by sorry

end Ilic2026
