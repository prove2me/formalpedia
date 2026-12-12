-- Prove2me | Theorems.hex_37.hex_8f.Thm_P06MomentGapTheorem
-- name    : P06MomentGapTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T19:31:08.124849+00:00
-- url     : https://prove2.me/theorems/378f57e9-0069-5ddd-97df-25f9ace699fd
-- title:
--   The small-mass Chebyshev moment deficit has exact quadratic order
-- statement:
--   For each integer $m\ge1$ there exist $c_m,\delta_m>0$ such that for all $H,M,T>0$ with $T/(MH)<\delta_m$ the feasible set is nonempty and its supremum $V$ satisfies
--   $$c_m H^{m-1}T^2/M\le H^m 2^{1-m} T - V\le m 2^{1-m} H^{m-1}T^2/M.$$
--   This gives the precise order, not the optimal coefficient.
-- source:
--   P06 bounded moment extremum, 12 December 2026. Contraction proof and common translations of Chebyshev nodes.

import Definitions.hex_1c.hex_e2.Def_P06MomentGap

theorem P06MomentGapTheorem : ∀ m : ℕ, 0 < m → P06MomentGap.Quadratic m := by sorry
