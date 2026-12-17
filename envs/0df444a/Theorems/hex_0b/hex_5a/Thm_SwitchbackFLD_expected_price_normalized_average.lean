-- Prove2me | Theorems.hex_0b.hex_5a.Thm_SwitchbackFLD_expected_price_normalized_average
-- name    : SwitchbackFLD.expected_price_normalized_average
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:03:23.353958+00:00
-- url     : https://prove2.me/theorems/0b5a15aa-3c69-54e8-a8eb-863e3ed2b602
-- title:
--   Price normalization recovers the unweighted cohort average
-- statement:
--   At a fixed horizon $T$, let $a_t$ be deterministic and let the price indices $I_t$ be independent draws from a common distribution $q$. For any price level $i$ of positive probability,
--   $$
--   \mathbb E\left[\frac{1}{Tq_i}\sum_{t=1}^T a_t\mathbf1_{I_t=i}\right]=\frac1T\sum_{t=1}^T a_t.
--   $$
--
--   The identity removes the random price indicators from the expected benchmark sales at a specified level.
-- source:
--   Wu et al., https://arxiv.org/pdf/2410.14904v2, Appendix C.2 p. 36 and Appendix D.1 p. 40, expected normalized benchmark sales.

import Definitions.hex_34.hex_96.Def_SwitchbackFLD_Estimators
open SwitchbackFLD

theorem SwitchbackFLD.expected_price_normalized_average {K T : ℕ} (q : Fin (K+1) → ℝ) (hs : ∑ i, q i = 1)
    (u : Fin (K+1)) (hu : q u ≠ 0) (a : ℕ → ℝ) :
    ∑ i : Fin T → Fin (K+1), (∏ j, q (i j)) * agg q a (extendPath i) T u = cesaro a T := by sorry
