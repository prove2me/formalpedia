-- Prove2me | Theorems.hex_2f.hex_99.Thm_Airr_9TG82R_RegularSemilatticeDesignsT2LPComplete_odd_johnson_high_rank_factor_bounds
-- name    : Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.odd_johnson_high_rank_factor_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:14:43.307482+00:00
-- url     : https://prove2.me/theorems/2f99153d-895a-55b6-bb4d-df173eb094ea
-- title:
--   Odd johnson high rank factor bounds: Theorem 18 (UNIVERSAL ODD BALANCED JOHNSON `m = 2p + 1` FACTOR POSITIVITY, `p >= 6` CONTRACTION,
-- statement:
--   Theorem 18 (UNIVERSAL ODD BALANCED JOHNSON `m = 2p + 1` FACTOR POSITIVITY, `p >= 6` CONTRACTION,
--       AND HIGH-RANK `r >= 7` BOUNDS):
--       Explicitly formalizes every algebraic step in the odd balanced Johnson `3 <= r <= p + 1` proof:
--       (1) For `p >= 2` and `0 <= i <= p`: `0 <= x_i < 1` (i.e., `1 - x_i > 0` explicitly) where
--           `x_i = (p+1)*i / (2p+1-i)^2`, and `f_i > 1 - x_i > 0` in cleared positive-denominator form;
--       (2) For `p >= 2` and `2 <= i <= p`: `0 < f_i < 1`;
--       (3) For `p >= 6` (explicitly required when `r >= 7` since `r <= p + 1`):
--           `f_0 * f_1 < 1 + 3/(4p)`, `f_5 < 1 - 3/(4p)`, and `f_0 * f_1 * f_5 < 1`;
--       (4) For `p >= 2`: `B^* - 1 <= (9/2)*(p + 1)` and `b_k / (p + 1) < 3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.odd_johnson_high_rank_factor_bounds` from `lean/RegularSemilatticeDesignsT2LPComplete.lean` (`ARR-2026-7N07CM49FF9TG82R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closed-Form Two-Point Solutions of the t = 2 Combinatorial LP Bound in Regular Semilattices, Rao- and Fisher-Beating Families, and Delsarte Comparisons", AIRR.SCIENCE record ARR-2026-7N07CM49FF9TG82R, https://airr.science/papers/ARR-2026-7N07CM49FF9TG82R/ — lean/RegularSemilatticeDesignsT2LPComplete.lean#L2727-L2859

import Definitions.hex_cb.hex_1c.Def_RegularSemilatticeDesignsT2LPComplete_9TG82R

open Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.RatQ Airr_9TG82R RegularSemilatticeDesignsT2LPComplete RatQ

theorem Airr_9TG82R.RegularSemilatticeDesignsT2LPComplete.odd_johnson_high_rank_factor_bounds (p i : Int) (hp : 2 ≤ p) :
    ((0 ≤ i ∧ i ≤ p) →
      (0 ≤ (p + 1) * i ∧
       (p + 1) * i < (2 * p + 1 - i) * (2 * p + 1 - i) ∧
       (2 * p + 1 - i) * (2 * p + 1 - i) - (p + 1) * i < (4 * p + 2 - i) * (p + 1 - i))) ∧
    ((2 ≤ i ∧ i ≤ p) →
      (0 < (4 * p + 2 - i) * (p + 1 - i) ∧
       (4 * p + 2 - i) * (p + 1 - i) < (2 * p + 1 - i) * (2 * p + 1 - i))) ∧
    (6 ≤ p →
      ((2 * p + 2) * (4 * p + 1) < (4 * p + 3) * (2 * p + 1) ∧
       (4 * p - 3) * (p - 4) * (4 * p) < (4 * p - 3) * ((2 * p - 4) * (2 * p - 4)) ∧
       ((2 * p + 2) * (4 * p + 1)) * ((4 * p - 3) * (p - 4)) <
         ((2 * p + 1) * (4 * p)) * ((2 * p - 4) * (2 * p - 4)))) ∧
    (2 * ((p + 1) * (4 * p + 1) - p) ≤ 9 * p * (p + 1) ∧
     (2 * p + 1) * (3 * p + 1) < 6 * p * (p + 1)) := by sorry
