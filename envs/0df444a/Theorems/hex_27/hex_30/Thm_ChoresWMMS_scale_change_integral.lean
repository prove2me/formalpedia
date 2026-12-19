-- Prove2me | Theorems.hex_27.hex_30.Thm_ChoresWMMS_scale_change_integral
-- name    : ChoresWMMS.scale_change_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:02:06.252899+00:00
-- url     : https://prove2.me/theorems/2730208b-a964-525a-8a74-d8061b06799b
-- title:
--   Scale change: $\int_0^\infty (F_a-F_b)\,dt/t=\int_a^b J(q)\,dq/q$ (eq. (15))
-- statement:
--   This is the scale-change identity behind equation (15) of the multiscale WMMS analysis.
--
--   Let $(p_h)_{h\in M}$ be finitely many prices, and write
--   $$
--   E(z)=\sum_h (p_h-z)^+,\qquad D(z)=\bigl|\{h:p_h>z\}\bigr|
--   $$
--   for the upper-tail excess and count. Let $\Phi\ge 0$ be a measurable profile (in the source, $\Phi(t)=t\,\omega(t)$). Write $F_q(t)=E(q\Phi(t))$ and $N_q(t)=q\Phi(t)\,D(q\Phi(t))$, and put $J(q)=\int_0^\infty N_q(t)\,\frac{dt}{t}$. Then for all scales $0<a\le b$,
--   $$
--   \int_0^\infty \bigl(F_a(t)-F_b(t)\bigr)\,\frac{dt}{t}\;=\;\int_a^b \frac{J(q)}{q}\,dq ,
--   $$
--   as an identity between integrals of nonnegative functions with values in $[0,\infty]$.
--
--   With $\{a,b\}=\{\rho,s\}$ this is equation (15), $\int_0^\infty (F_s-F_\rho)\,\frac{dt}{t}=-\int_\rho^s J(q)\,\frac{dq}{q}$, for either orientation of the scale interval. Together with the logarithmic telescoping identity (14) and the pointwise packing inequality (13), it turns (13) into the all-scale inequality (12) of Lemma 4.7.
--
--   **Formalization Note** Both sides are lower Lebesgue integrals (`lintegral`) of `ENNReal.ofReal` of the integrands. The integrand $(F_a-F_b)/t$ is nonnegative because $E$ is nonincreasing, so no integrability hypotheses are needed. The scale interval is $(a,b]$, which has the same integral as $[a,b]$.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', arXiv:2610.15520, Section 4.1.4, eq. (11) and proof of Lemma 4.7, eq. (15), p. 9; mission resource companion to arXiv:2510.06581v2.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset MeasureTheory Set

theorem scale_change_integral {M : Type} [Fintype M] (p : M → ℝ) (Φ : ℝ → ℝ) (hΦm : Measurable Φ)
    (hΦ : ∀ t, 0 ≤ Φ t) (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal
        ((∑ h, max (p h - a * Φ t) 0 - ∑ h, max (p h - b * Φ t) 0) / t) =
      ∫⁻ q in Ioc a b, ENNReal.ofReal (1 / q) *
        ∫⁻ t in Ioi 0, ENNReal.ofReal
          (q * Φ t * ((univ.filter (fun h => q * Φ t < p h)).card : ℝ) / t) := by sorry

end ChoresWMMS
