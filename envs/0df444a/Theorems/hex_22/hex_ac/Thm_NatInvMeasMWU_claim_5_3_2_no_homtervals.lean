-- Prove2me | Theorems.hex_22.hex_ac.Thm_NatInvMeasMWU_claim_5_3_2_no_homtervals
-- name    : NatInvMeasMWU.claim_5_3_2_no_homtervals
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:53:30.838649+00:00
-- url     : https://prove2.me/theorems/22ac2233-ac32-5cec-aabf-45ecb5e63bbd
-- title:
--   Claim 5.3.2: the conjugate map has no homtervals in the core
-- statement:
--   Let $F(y) = y + b - \dfrac{1}{e^{-ay}+1}$ with $27.5 \le a \le 40$, $1/4 \le b \le 1/2$, critical points $y_l < y_r$ and fixed point $y_f$, and assume the Misiurewicz coincidences $F^2(y_r) = y_l$ and $F^3(y_l) = y_f$. Let $K = [F(y_r), F(y_l)]$ be the core interval and $\lambda$ Lebesgue measure.
--
--   Then $F$ has no homtervals in $K$: for every non-degenerate interval $[u,v] \subseteq K$ there is an $n$ such that $F^n$ is not injective on $[u,v]$. Equivalently, no non-degenerate interval stays clear of the critical points $y_l, y_r$ under all forward images.
--
--   $$
--   \forall\, [u,v]\subseteq K,\ u<v:\qquad \exists\, n\ge 0,\quad F^n|_{[u,v]} \text{ is not injective}.
--   $$
--
--   The absence of homtervals is the topological input to ergodicity. It excludes wandering intervals and intervals attracted to periodic orbits. Misiurewicz derives it from the uniform absolute continuity of the push-forwards of Lebesgue measure together with the negative Schwarzian derivative.
-- source:
--   M. Misiurewicz, Absolutely continuous measures for certain maps of an interval, Publ. Math. IHÉS 53 (1981), Section 4, Theorem (4.6) and its proof (no homtervals); applied to the conjugate MWU map F of arXiv:2607.21805v1, eq. (12) p. 9, Claim 5.3.2 pp. 14-15

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic
import Definitions.hex_b3.hex_9d.Def_NatInvMeasMWU_Interval
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped ENNReal

namespace NatInvMeasMWU

theorem claim_5_3_2_no_homtervals (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    ∀ u v : ℝ, Fconj a b (yr a) ≤ u → u < v → v ≤ Fconj a b (yl a) →
      ∃ n : ℕ, ¬ InjOn ((Fconj a b)^[n]) (Icc u v) := by
  sorry

end NatInvMeasMWU
