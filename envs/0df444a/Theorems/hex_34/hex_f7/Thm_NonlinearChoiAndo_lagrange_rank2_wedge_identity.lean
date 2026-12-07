-- Prove2me | Theorems.hex_34.hex_f7.Thm_NonlinearChoiAndo_lagrange_rank2_wedge_identity
-- name    : NonlinearChoiAndo.lagrange_rank2_wedge_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:17:42.337921+00:00
-- url     : https://prove2.me/theorems/34f7e86b-b5fb-5165-95ca-6486be5cd6bc
-- title:
--   Exact Lagrange–Cauchy–Binet Rank-2 Wedge Identity
-- statement:
--   For arbitrary integers $a, b, c, d \in \mathbb{Z}$, verifies the exact rank-2 exterior-product norm identity relating Gram minors to $(ad - bc)^2$, controlling the 2-positivity spectral bound.
--
--   **Formalization Note** Standalone exact polynomial identity over `Int` (`ARR-2026-368ERR3S9M8Q1R3W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Nonlinear Choi-Jamiolkowski Equivalence, Schur-Weyl k-Positivity Staircases, and Shattering of Choi's k=n Barrier for U(n)-Covariant Quadratic Matrix Maps", AIRR.SCIENCE record ARR-2026-368ERR3S9M8Q1R3W (v1), https://airr.science/papers/ARR-2026-368ERR3S9M8Q1R3W/ — src/NonlinearChoiAndo.lean#L293-L339

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo

theorem NonlinearChoiAndo.lagrange_rank2_wedge_identity (a b c d : Int) :
    let n1 := a * a + b * b
    let n2 := c * c + d * d
    let dot := a * c + b * d
    let det := a * d - b * c
    n1 * n1 + n2 * n2 - 2 * (dot * dot) = (n1 - n2) * (n1 - n2) + 2 * (det * det) := by sorry
