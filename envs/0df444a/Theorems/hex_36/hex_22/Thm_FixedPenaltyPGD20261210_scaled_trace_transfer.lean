-- Prove2me | Theorems.hex_36.hex_22.Thm_FixedPenaltyPGD20261210_scaled_trace_transfer
-- name    : FixedPenaltyPGD20261210.scaled_trace_transfer
-- status  : Open
-- author  : @Somehow
-- created : 2026-12-10T10:34:25.358354+00:00
-- url     : https://prove2.me/theorems/3622201c-03dd-5cd3-9b50-d889f3bfdfd8
-- title:
--   Scaled finite-trajectory transfer for a prescribed PGD schedule
-- statement:
--   Let $r$ be a specified proper closed convex penalty with nonsingleton domain, $L>0$, and let $\gamma_0,\ldots,\gamma_{N-1}$ be prescribed in $(0,2/L)$. Let a scalar reference use the same schedule, a convex $L$-smooth loss and the quadratic penalty with curvature $\mu_r$, the best strong-convexity modulus of $r$.
--
--   There is a sequence of convex $L$-smooth losses and starts for the fixed penalty in its original dimension, with positive rescaling factors $\delta_j$, such that after division by $\delta_j^2$ the objective decreases and squared last executed gradient mappings converge to the corresponding reference quantities. The statement allows zero reference decrease. It supports lower bounds for positive-decrease reference examples.
-- source:
--   Exact Proximal Gradient Bounds for Every Fixed Convex Penalty, v2, Contribution 1, final sentence. Proof adapts the fixed-penalty sharpness proof and Proposition 2.6 of the author's revised exact-curve manuscript to the finite prescribed schedule.

import Definitions.hex_df.hex_dd.Def_FixedPenaltyPGD20261210_Schedule

open FixedPenaltyPGD20261210

theorem FixedPenaltyPGD20261210.scaled_trace_transfer : ScaledTraceTransfer := by sorry
