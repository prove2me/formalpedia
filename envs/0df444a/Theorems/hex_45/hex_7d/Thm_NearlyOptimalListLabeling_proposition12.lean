-- Prove2me | Theorems.hex_45.hex_7d.Thm_NearlyOptimalListLabeling_proposition12
-- name    : NearlyOptimalListLabeling.proposition12
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T22:00:33.286088+00:00
-- url     : https://prove2.me/theorems/457d8cd8-c16d-5ed1-b3b6-2c0e0373339d
-- title:
--   Proposition 12 — a necessary drop on an expensive path
-- statement:
--   Suppose the path of an insertion ends at an expensive leaf. There exist consecutive branch levels $a,\ldots,b$ on that path such that
--   $$
--   \sum_{i=a}^{b}\widehat{\Delta}_i\le-0.23.
--   $$
--
--   The selected interval lies strictly before the leaf level and excludes any padded levels.
--
--   **Formalization note.** The input is a fixed nonempty prefix in the large-size regime at the chosen positive tuning. The path is indexed from zero. Both interval endpoints are branch levels, and the stopped-increment sum still uses the exact $-0.23$ threshold after rounding.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §5.2, pp. 13–14. https://arxiv.org/pdf/2405.00807v1#page=14

import Definitions.hex_d8.hex_c8.Def_NearlyOptimalListLabeling_History

namespace NearlyOptimalListLabeling

theorem proposition12 (a b : ℝ) (hb : 0 < b) (hab : 100 * b ≤ a) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      let p : Tuning := ⟨m / 2, a, b⟩
      ∀ (leaf : LeafRule) (initial inserts : List ℕ)
        (hinput : Execution.AdmissibleInput m initial inserts) (hne : 0 < inserts.length),
      ∀ sample ∈ (PathSample.law p leaf m initial inserts hne).support,
        sample.endsExpensive →
        ∃ first last : ℕ, first ≤ last ∧ last + 1 < sample.depth ∧
          sample.sumDrifts p first last ≤ -(23 / 100 : ℝ) := by sorry

end NearlyOptimalListLabeling
