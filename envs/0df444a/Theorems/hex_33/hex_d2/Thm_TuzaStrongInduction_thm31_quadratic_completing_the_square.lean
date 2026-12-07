-- Prove2me | Theorems.hex_33.hex_d2.Thm_TuzaStrongInduction_thm31_quadratic_completing_the_square
-- name    : TuzaStrongInduction.thm31_quadratic_completing_the_square
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T16:27:06.517669+00:00
-- url     : https://prove2.me/theorems/33d296a5-9924-5e74-97a6-a4247d545e5d
-- title:
--   Completing-the-Square Identity for the Tuza Fixed-Point Quadratic
-- statement:
--   For arbitrary integers $p, q \in \mathbb{Z}$, multiplying the fixed-point quadratic $36p^2 - 439pq + 945q^2$ by $144$ completes the square with discriminant $D = 56641 = 439^2 - 4 \cdot 36 \cdot 945$:
--
--   $$144\bigl(36p^2 - 439pq + 945q^2\bigr) \;=\; (72p - 439q)^2 - D\,q^2.$$
--
--   This exact identity bridges integer inequalities and the irrational fixed point $\alpha^* = (439 - \sqrt{56641})/72$ without requiring real-number arithmetic.
--
--   **Formalization Note** Pure integer algebraic identity (`ARR-2026-44H4743DA58AGA2Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Strong Induction on the Old-Edge Core and Multiplicity Privacy: Breaking the 81/29 Barrier for Tuza's Conjecture", AIRR.SCIENCE record ARR-2026-44H4743DA58AGA2Q (v1), https://airr.science/papers/ARR-2026-44H4743DA58AGA2Q/ — src/TuzaStrongInduction.lean#L976-L1017

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction

theorem TuzaStrongInduction.thm31_quadratic_completing_the_square (p q : Int) :
    144 * (36 * p * p - 439 * p * q + 945 * q * q)
    = (72 * p - 439 * q) * (72 * p - 439 * q) - D * q * q := by sorry
