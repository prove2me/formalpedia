-- Prove2me | Theorems.hex_0d.hex_94.Thm_NatInvMeasMWU_claim_5_3_2_density_bound
-- name    : NatInvMeasMWU.claim_5_3_2_density_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:00:54.45212+00:00
-- url     : https://prove2.me/theorems/0d94867e-890f-5ab7-b436-4c7746e505fb
-- title:
--   Claim 5.3.2: density bound $|K|/\mathrm{dist}(\cdot,P)$ for push-forwards of Lebesgue measure
-- statement:
--   Let $F(y) = y + b - \dfrac{1}{e^{-ay}+1}$ with $27.5 \le a \le 40$, $1/4 \le b \le 1/2$, critical points $y_l < y_r$ and fixed point $y_f$, and assume $F^2(y_r) = y_l$ and $F^3(y_l) = y_f$. Let $K = [p_0, p_5]$ with $p_0 = F(y_r)$ and $p_5 = F(y_l)$, and let
--
--   $$
--   P = \{\,p_0,\; y_l,\; p_5,\; p_1 = F(p_5),\; y_f\,\}
--   $$
--
--   be the postcritical set together with the endpoints of $K$ (it is forward invariant: $p_0 \mapsto y_l \mapsto p_5 \mapsto p_1 \mapsto y_f \mapsto y_f$).
--
--   Then the push-forwards of Lebesgue measure on $K$ have densities bounded by $|K|/\operatorname{dist}(\cdot, P)$: for every $n \ge 0$, every $\delta > 0$ and every measurable $S \subseteq \mathbb R$ all of whose points lie at distance at least $\delta$ from each point of $P$,
--
--   $$
--   \lambda\bigl(K \cap F^{-n}(S)\bigr) \le \frac{|K|}{\delta}\,\lambda(S), \qquad |K| = p_5 - p_0 .
--   $$
--
--   This is Misiurewicz's Proposition (3.2) for the conjugate MWU map. On each interval of monotonicity $J$ of $F^n$ in $K$ the endpoints are mapped into $P$, and since $F$ (hence $F^n$) has negative Schwarzian derivative, $|(F^n)'|^{-1/2}$ is convex on $J$, which gives $|(F^n)'(x)|\,|J| \ge \operatorname{dist}(F^n x, P)$. Summing over the laps (whose total length is at most $|K|$) yields the bound.
-- source:
--   M. Misiurewicz, Absolutely continuous measures for certain maps of an interval, Publ. Math. IHÉS 53 (1981), Proposition (3.2), p. 19 (and Lemma (3.1)); applied to the conjugate MWU map F of arXiv:2607.21805v1, eq. (12) p. 9, Claim 5.3.2 pp. 14-15

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic
import Definitions.hex_b3.hex_9d.Def_NatInvMeasMWU_Interval
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped ENNReal

namespace NatInvMeasMWU

theorem claim_5_3_2_density_bound (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    ∀ (n : ℕ) (S : Set ℝ) (δ : ℝ), MeasurableSet S → 0 < δ →
      (∀ y ∈ S, δ ≤ |y - Fconj a b (yr a)| ∧ δ ≤ |y - yl a| ∧ δ ≤ |y - Fconj a b (yl a)| ∧
        δ ≤ |y - Fconj a b (Fconj a b (yl a))| ∧ δ ≤ |y - yf a b|) →
      volume (Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ∩ (Fconj a b)^[n] ⁻¹' S) ≤
        ENNReal.ofReal ((Fconj a b (yl a) - Fconj a b (yr a)) / δ) * volume S := by
  sorry

end NatInvMeasMWU
