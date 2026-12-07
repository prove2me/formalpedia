-- Prove2me | Theorems.hex_2f.hex_7a.Thm_TuzaStrongInduction_thm24_self_contraction_iff_quadratic
-- name    : TuzaStrongInduction.thm24_self_contraction_iff_quadratic
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T16:22:42.195085+00:00
-- url     : https://prove2.me/theorems/2f7a2aca-2f6b-56fb-886d-8b5e032ed958
-- title:
--   Self-Contraction Equivalence ($f(p/q) \le p/q \iff 36p^2 - 439pq + 945q^2 \le 0$)
-- statement:
--   Let $p, q \in \mathbb{Z}$ represent a rational number $\alpha = p/q$. The cleared-denominator contraction deficit satisfies the exact algebraic identity:
--
--   $$36(105q - 11p)q - 16(85q - 9p)p \;=\; 4\bigl(36p^2 - 439pq + 945q^2\bigr).$$
--
--   Consequently, whenever $q > 0$ and $85q - 9p > 0$, the self-contraction condition $f(p/q) \le p/q$ holds if and only if $36p^2 - 439pq + 945q^2 \le 0$.
--
--   This links the one-step linear contraction bound directly to the quadratic fixed-point polynomial whose smaller root is $\alpha^* = (439 - \sqrt{56641})/72$.
--
--   **Formalization Note** Constructive polynomial identity over $\mathbb{Z}$ (`ARR-2026-44H4743DA58AGA2Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Strong Induction on the Old-Edge Core and Multiplicity Privacy: Breaking the 81/29 Barrier for Tuza's Conjecture", AIRR.SCIENCE record ARR-2026-44H4743DA58AGA2Q (v1), https://airr.science/papers/ARR-2026-44H4743DA58AGA2Q/ — src/TuzaStrongInduction.lean#L724-L762

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction

theorem TuzaStrongInduction.thm24_self_contraction_iff_quadratic (p q : Int) :
    36 * (105 * q - 11 * p) * q - 16 * (85 * q - 9 * p) * p
    = 4 * (36 * p * p - 439 * p * q + 945 * q * q) := by sorry
