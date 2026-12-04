-- Prove2me | Theorems.hex_0f.hex_5a.Thm_OnlineListLabeling_proposition19_squaredImbalance
-- name    : OnlineListLabeling.proposition19_squaredImbalance
-- status  : Open
-- author  : @ajhconway
-- created : 2026-12-03T19:39:17.541482+00:00
-- url     : https://prove2.me/theorems/0f5a82cb-9d6b-515d-9438-0a6ffb7cc697
-- title:
--   Proposition 19 — squared imbalances across scales
-- statement:
--   For any configuration $A$ of $n=(1-\varepsilon)m$ elements, average the adjusted imbalance over circular blocks of each dyadic size $j\in J$. Then $\sum_{j\in J}\Delta_j(A)^2=O(\varepsilon^2)$. The scale set and the live-block cutoff use the standing conventions from §6.
-- source:
--   Bender et al., arXiv:2203.02763v3, p. 16, Proposition 19. https://arxiv.org/pdf/2203.02763v3#page=17

import Definitions.hex_92.hex_e8.Def_OnlineListLabeling_BlockImbalance

namespace OnlineListLabeling

theorem proposition19_squaredImbalance :
    ∃ c₀ : ℝ, 2 ≤ c₀ ∧ ∀ c ≥ c₀, ∃ C : ℝ, 0 < C ∧ ∃ m₀ : ℕ, 8 ≤ m₀ ∧
      ∀ (m n : ℕ) (ε : ℝ) (A : Layout m n), m₀ ≤ m → lowerDensity m n ε →
        reciprocalCubeRoot m ≤ ε → ε ≤ 1 / c →
          (∑ j ∈ scales m, meanImbalance A c ε j ^ 2) ≤ C * ε ^ 2 := by sorry

end OnlineListLabeling
