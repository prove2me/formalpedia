-- Prove2me | Theorems.hex_14.hex_91.Thm_NonlinearChoiAndo_schur_weyl_dim_conservation
-- name    : NonlinearChoiAndo.schur_weyl_dim_conservation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:16:35.150664+00:00
-- url     : https://prove2.me/theorems/14918399-210e-504d-b56c-055a33c14437
-- title:
--   Universal Schur–Weyl Dimension Conservation in $\mathbb{C}^{n^3}$
-- statement:
--   For every dimension $n \ge 2$, the four simultaneous $U(n)$-invariant Schur–Weyl eigenspaces of the $n^3 \times n^3$ linearized Choi operators $(C_S, C_H, C_T, C_J)$ account for the full dimension $n^3$:
--
--   $$n(n - 1)(n + 2) + n(n - 2)(n + 1) + 4n \;=\; 2n^3.$$
--
--   Dividing by $2$ confirms exact spectral completeness of the four-sector polyhedral NL-CP characterization for every $n \ge 2$.
--
--   **Formalization Note** Constructive identity over `Nat` for all $n \ge 2$ (`ARR-2026-368ERR3S9M8Q1R3W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Nonlinear Choi-Jamiolkowski Equivalence, Schur-Weyl k-Positivity Staircases, and Shattering of Choi's k=n Barrier for U(n)-Covariant Quadratic Matrix Maps", AIRR.SCIENCE record ARR-2026-368ERR3S9M8Q1R3W (v1), https://airr.science/papers/ARR-2026-368ERR3S9M8Q1R3W/ — src/NonlinearChoiAndo.lean#L91-L113

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo

theorem NonlinearChoiAndo.schur_weyl_dim_conservation (n : Nat) (hn : 2 ≤ n) :
    n * (n - 1) * (n + 2) + n * (n - 2) * (n + 1) + 4 * n = 2 * (n * (n * n)) := by sorry
