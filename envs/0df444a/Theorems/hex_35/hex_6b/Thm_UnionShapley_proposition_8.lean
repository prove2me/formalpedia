-- Prove2me | Theorems.hex_35.hex_6b.Thm_UnionShapley_proposition_8
-- name    : UnionShapley.proposition_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:50.447539+00:00
-- url     : https://prove2.me/theorems/356b34c7-d73d-501d-a309-d57f3e34eef1
-- title:
--   Proposition 8 — Linearity and Symmetry iff size-dependent weights
-- statement:
--   A group value is linear and symmetric if and only if its dividend weights depend only on the sizes of the assessed coalition, dividend coalition, and their intersection.
--
--   Differences from the source:
--   - encoding: games (N, v) on arbitrary finite player sets N with v : 2^N → ℝ; values are functions of such games → players are natural numbers, N : Finset ℕ, and v : Finset ℕ → ℝ is read on subsets of N; PlayerValue/GroupValue bundle locality (they depend on v only through restrictGame N v); reason: one fixed infinite player universe in which every finite player set occurs, as the paper's Null Player Out and its infinite weight families presuppose; locality makes a Lean value exactly a function of the game (N, v)
-- source:
--   Kępczyński and Skibski, arXiv:2505.21122v4, Proposition 8, p. 11 (PDF 11)

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core

namespace UnionShapley

/-- Kępczyński–Skibski, Proposition 8; `p s t q` stands for `p^{s,q}_t`. -/
theorem proposition_8 (φ : GroupValue) :
    (GroupLinearity φ ∧ GroupSymmetry φ) ↔
      ∀ N : Finset ℕ, ∃ p : ℕ → ℕ → ℕ → ℝ,
        ∀ (v : Game) (S : Finset ℕ), S ⊆ N → S.Nonempty →
          φ N v S = ∑ T ∈ N.powerset.filter Finset.Nonempty,
            p S.card T.card (S ∩ T).card * dividend v T := by sorry

end UnionShapley
