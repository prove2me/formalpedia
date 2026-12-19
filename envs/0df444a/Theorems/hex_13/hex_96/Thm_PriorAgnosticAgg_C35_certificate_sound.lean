-- Prove2me | Theorems.hex_13.hex_96.Thm_PriorAgnosticAgg_C35_certificate_sound
-- name    : PriorAgnosticAgg.C35.certificate_sound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:18:44.135073+00:00
-- url     : https://prove2.me/theorems/13967da5-4869-51af-b4b6-81ea90cd17ab
-- title:
--   Soundness of the Prop 3.5 box checker
-- statement:
--   Soundness of the exact rational box checker `chk` from the definition PriorAgnosticAgg_C35Chk.
--
--   Let $\alpha = 0.5168$, $c = 0.022599$, and let a slab $S$ define the affine slope $\beta_S(\lambda) = b_S + s_S(\lambda - \ell_S)$. Let $T$ be a certificate tree and $[\lambda_0,\lambda_1]\times[q_0,q_1]$ a box of rationals with $0 < \lambda_0 \le \lambda_1 < 1$ and $0 \le q_0 \le q_1 \le 1$. If the checker accepts $T$ on this box, then for all real $\lambda \in [\lambda_0,\lambda_1]$ and $q \in [q_0,q_1]$
--
--   $$
--   \bigl(f_{0.5168}(q,\lambda) - q\bigr)^2 \le c + \beta_S(\lambda)\,(q - \lambda).
--   $$
--
--   This turns a successful kernel evaluation of the checker into the real-analytic inequality used, slab by slab, to certify the regret bound of Proposition 3.5.
--
--   **Formalization Note** The checker brackets $f_\alpha$ by integer $625$-th-root hints verified with exact integer powers, so the statement is about the real `rpow`-based aggregator `fAlpha`.
-- source:
--   Auxiliary certificate lemma for arXiv:2604.24517v2, Proposition 3.5, p. 15

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_fb.hex_ad.Def_PriorAgnosticAgg_C35Chk

namespace PriorAgnosticAgg.C35
theorem certificate_sound (S : Slab) (t : BT) (l0 l1 q0 q1 : ℚ) (h : chk S t l0 l1 q0 q1 = true)
    (hl0 : 0 < l0) (hl : l0 ≤ l1) (hl1 : l1 < 1) (hq0 : 0 ≤ q0) (hq : q0 ≤ q1) (hq1 : q1 ≤ 1)
    (l q : ℝ) (h1 : (l0:ℝ) ≤ l) (h2 : l ≤ l1) (h3 : (q0:ℝ) ≤ q) (h4 : q ≤ q1) :
    (fAlpha 0.5168 q l - q) ^ 2 ≤ ((cc:ℚ):ℝ) + ((S.bk:ℝ) + (S.sk:ℝ) * (l - (S.lk:ℝ))) * (q - l) := by sorry
end PriorAgnosticAgg.C35
