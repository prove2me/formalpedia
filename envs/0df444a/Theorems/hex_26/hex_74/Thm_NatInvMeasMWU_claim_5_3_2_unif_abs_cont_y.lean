-- Prove2me | Theorems.hex_26.hex_74.Thm_NatInvMeasMWU_claim_5_3_2_unif_abs_cont_y
-- name    : NatInvMeasMWU.claim_5_3_2_unif_abs_cont_y
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:46:35.963925+00:00
-- url     : https://prove2.me/theorems/2674b535-872e-5512-91b2-bcaea3c1c9c7
-- title:
--   Claim 5.3.2: uniform absolute continuity of preimages under the conjugate map F
-- statement:
--   Let $F(y) = y + b - \dfrac{1}{e^{-ay}+1}$ with $27.5 \le a \le 40$, $1/4 \le b \le 1/2$, critical points $y_l < y_r$ and fixed point $y_f$, and assume the Misiurewicz coincidences
--
--   $$
--   F^2(y_r) = y_l, \qquad F^3(y_l) = y_f .
--   $$
--
--   Let $K = [F(y_r), F(y_l)]$ be the core interval and $\lambda$ Lebesgue measure on $\mathbb R$. Then the preimages of small sets under the iterates of $F$, restricted to $K$, are uniformly small: for every $\varepsilon > 0$ there is $\eta > 0$ such that for every measurable $S \subseteq \mathbb R$ with $\lambda(S) < \eta$,
--
--   $$
--   \lambda\bigl(K \cap F^{-n}(S)\bigr) \le \varepsilon \qquad \text{for all } n \ge 0 .
--   $$
--
--   This is Misiurewicz's Proposition (3.8) for the conjugate MWU map, in the coordinates $y$ where the map is a perturbation of a translation. It is the quantitative heart of the existence of an absolutely continuous invariant measure in Claim 5.3.2: away from the finite postcritical set the density of $F^n_*\lambda|_K$ is bounded by Koebe-type distortion estimates (negative Schwarzian derivative), and near the postcritical points the square-root singularities created at the critical points are summable because the critical orbits end at a repelling fixed point.
--
--   **Formalization Note** $\varepsilon,\eta \in [0,\infty]$.
-- source:
--   M. Misiurewicz, Absolutely continuous measures for certain maps of an interval, Publ. Math. IHÉS 53 (1981), Proposition (3.8), p. 30 (with Proposition (3.2), p. 19, and Lemmas (3.4)-(3.7)); applied to the conjugate MWU map F of arXiv:2607.21805v1, eq. (12) p. 9 and Claim 5.3.2 pp. 14-15

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic
import Definitions.hex_b3.hex_9d.Def_NatInvMeasMWU_Interval
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace NatInvMeasMWU

theorem claim_5_3_2_unif_abs_cont_y (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ η : ℝ≥0∞, 0 < η ∧ ∀ S : Set ℝ, MeasurableSet S → volume S < η →
      ∀ n : ℕ, volume (Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ∩ (Fconj a b)^[n] ⁻¹' S) ≤ ε := by
  sorry

end NatInvMeasMWU
