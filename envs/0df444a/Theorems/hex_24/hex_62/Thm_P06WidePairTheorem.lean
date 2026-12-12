-- Prove2me | Theorems.hex_24.hex_62.Thm_P06WidePairTheorem
-- name    : P06WidePairTheorem
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T19:19:20.612569+00:00
-- url     : https://prove2.me/theorems/2462e32c-8669-5f0b-8a16-5e6d9dd32c6d
-- title:
--   Unbounded incidence treewidth and a quadratic clause-only IPS formula for a minimally unsatisfiable family
-- statement:
--   For $m\ge2$, the $m^2$ clauses $x_i\lor y_j$ together with $\bigvee_i\neg x_i$ and $\bigvee_j\neg y_j$ are minimally unsatisfiable. Every rooted decomposition even of the cross-clause incidence subgraph has a bag of size at least $m+1$. An explicit formula with at most $2m^2+3m+4$ binary gates and source total degree at most $2m-1$ gives a clause-only IPS refutation. Its two evaluations hold over every commutative ring of characteristic two.
-- source:
--   P06 two-block construction, 12 December 2026 at 07:55 UTC.

import Definitions.hex_88.hex_07.Def_P06WidePair

theorem P06WidePairTheorem : ∀ m : ℕ, 2 ≤ m → P06WidePair.Minimal m ∧ P06WidePair.Wide m ∧ P06WidePair.Expr.Short m := by sorry
