-- Prove2me | Theorems.hex_39.hex_b6.Thm_NatInvMeasMWU_claim_5_3_2_koebe_lap
-- name    : NatInvMeasMWU.claim_5_3_2_koebe_lap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:07:35.836113+00:00
-- url     : https://prove2.me/theorems/39b65abd-56ee-5d9f-8678-e20a5a2ea288
-- title:
--   Claim 5.3.2: Koebe distortion bound on laps of iterates of the conjugate map
-- statement:
--   Let $F(y) = y + b - \dfrac{1}{e^{-ay}+1}$ with $27.5 \le a \le 40$, $1/4 \le b \le 1/2$, critical points $y_l < y_r$ and fixed point $y_f$, and assume the Misiurewicz coincidences $F^2(y_r) = y_l$ and $F^3(y_l) = y_f$. Let $K = [F(y_r), F(y_l)]$ be the core interval and $P=\{F(y_r),\,y_l,\,F(y_l),\,F^2(y_l),\,y_f\}$ the (forward invariant) postcritical set.
--
--   **Koebe distortion on laps.** Let $\delta>0$, $n\ge0$ and $x\in K$, and suppose $F^n(x)$ is at distance at least $3\delta$ from every point of $P$. Then there is an interval $[s,t]\subseteq K$ containing $x$ with the following properties.
--
--   1. $F^n$ is injective on $[s,t]$.
--   2. $F^n$ maps $[s,t]$ onto $[F^n(x)-\delta,\,F^n(x)+\delta]$.
--   3. $F^n$ has distortion at most $9$ there: for all $y,w\in[s,t]$,
--
--   $$
--   |(F^n)'(y)| \le 9\,|(F^n)'(w)| .
--   $$
--
--   This is the bounded-distortion input to the ergodicity proof. The lap of $F^n$ containing $x$ is mapped onto an interval with endpoints in $P$, so it contains $[F^n(x)-2\delta,F^n(x)+2\delta]$. Because $F$ has negative Schwarzian derivative, the Koebe principle with space ratio $\tau=1/2$ bounds the distortion on the middle part by $((1+\tau)/\tau)^2=9$.
-- source:
--   M. Misiurewicz, Absolutely continuous measures for certain maps of an interval, Publ. Math. IHÉS 53 (1981), Lemma (3.1)/(3.3) (convexity of $|(f^n)'|^{-1/2}$ on laps and the resulting distortion bound) and Section 6; Koebe principle as in de Melo–van Strien, One-Dimensional Dynamics, Thm IV.1.2; applied to the conjugate MWU map F of arXiv:2607.21805v1, eq. (12) p. 9, Claim 5.3.2 pp. 14-15

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic
import Definitions.hex_b3.hex_9d.Def_NatInvMeasMWU_Interval
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped ENNReal

namespace NatInvMeasMWU

theorem claim_5_3_2_koebe_lap (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    ∀ (δ : ℝ) (n : ℕ) (x : ℝ), 0 < δ → x ∈ Icc (Fconj a b (yr a)) (Fconj a b (yl a)) →
      (3 * δ ≤ |(Fconj a b)^[n] x - Fconj a b (yr a)| ∧ 3 * δ ≤ |(Fconj a b)^[n] x - yl a| ∧
        3 * δ ≤ |(Fconj a b)^[n] x - Fconj a b (yl a)| ∧
        3 * δ ≤ |(Fconj a b)^[n] x - Fconj a b (Fconj a b (yl a))| ∧
        3 * δ ≤ |(Fconj a b)^[n] x - yf a b|) →
      ∃ s t : ℝ, Fconj a b (yr a) ≤ s ∧ s ≤ x ∧ x ≤ t ∧ t ≤ Fconj a b (yl a) ∧
        InjOn ((Fconj a b)^[n]) (Icc s t) ∧
        (Fconj a b)^[n] '' Icc s t = Icc ((Fconj a b)^[n] x - δ) ((Fconj a b)^[n] x + δ) ∧
        ∀ y ∈ Icc s t, ∀ w ∈ Icc s t,
          |deriv ((Fconj a b)^[n]) y| ≤ 9 * |deriv ((Fconj a b)^[n]) w| := by
  sorry

end NatInvMeasMWU
