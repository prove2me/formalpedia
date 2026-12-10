-- Prove2me | Theorems.hex_0a.hex_5c.Thm_BassanSimonSkermanSpiro2026_stability_near_five_ninths
-- name    : BassanSimonSkermanSpiro2026.stability_near_five_ninths
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:36:08.393023+00:00
-- url     : https://prove2.me/theorems/0a5cad4e-c0fe-5f1c-8480-f1fe28e91ab3
-- title:
--   Theorem 1.5: stability near 5/9
-- statement:
--   For every eps > 0 there are delta > 0 and n0 such that every n-vertex graph without isolated vertices, n >= n0, at edit distance more than eps n from K_{3,n-3}, is a star or has conductance at most 5/9 - delta.
-- source:
--   M. Bassan, D. G. Simon, F. Skerman and S. Spiro, What are the Possible Values of the Conductance of a Graph?, arXiv:2612.13221v1 (2026), Theorem 1.5

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib

namespace BassanSimonSkermanSpiro2026

theorem stability_near_five_ninths (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      NoIsolated G → ¬ WithinEditDistance G (K3Rest n) (ε * n) →
        (conductance G : ℝ) ≤ 5 / 9 - δ ∨ IsStar G := by sorry

end BassanSimonSkermanSpiro2026
