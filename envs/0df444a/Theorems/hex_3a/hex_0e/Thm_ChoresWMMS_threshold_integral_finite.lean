-- Prove2me | Theorems.hex_3a.hex_0e.Thm_ChoresWMMS_threshold_integral_finite
-- name    : ChoresWMMS.threshold_integral_finite
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:36:56.335454+00:00
-- url     : https://prove2.me/theorems/3a0efe01-5828-54cd-a5d6-ba925f7d4c8d
-- title:
--   $J(q)=\int_0^\infty N_q(t)\,dt/t<\infty$ (Section 4.1.4)
-- statement:
--   The aggregated threshold contribution $J(q)$ is finite (Section 4.1.4, after (11)).
--
--   Let $N$ be a finite set of agents with positive weights $w_i$ whose maximum is $w^*$, dual multipliers $\lambda_i\ge0$, and let $M$ be a finite set of chores with prices $p_h\ge0$. Let
--   $$
--   \omega(t)=\max\{w_i:\lambda_i\le t\}\quad(\max\emptyset=0),\qquad D(z)=|\{h:p_h>z\}|,\qquad N_q(t)=q\,t\,\omega(t)\,D\big(q\,t\,\omega(t)\big).
--   $$
--   Then for every scale $q>0$,
--   $$
--   J(q)=\int_0^\infty N_q(t)\,\frac{dt}{t}<\infty .
--   $$
--
--   The source notes that $J(q)$ "is finite and nonnegative", because $N_q(t)\le q\,m\,w^*\,t$ near zero and $N_q(t)=0$ for all sufficiently large $t$. Finiteness is what allows $J$ to enter the all-scale inequality (12) and the cancellation argument of Theorem 4.8 as a real-valued quantity.
--
--   **Formalization Note** $J(q)$ is the Lebesgue integral of the nonnegative extended-real function $t\mapsto N_q(t)/t$ over $(0,\infty)$, exactly as in the formal statement of the all-scale inequality.
-- source:
--   Nguyen, Elbassioni, Rothe (arXiv:2610.15520), Section 4.1.4, p. 8, after Eq. (11): 'Note that J(q) is finite and nonnegative. ... In addition, near zero, N_q(t) ≤ q m w* t, and for sufficiently large t, ω(t) = w* and N_q(t) = 0.'

import Mathlib

namespace ChoresWMMS

open Finset MeasureTheory Set

theorem threshold_integral_finite {N M : Type} [Fintype N] [Fintype M] (w lam : N → ℝ) (hw : ∀ i, 0 < w i)
    (hlam : ∀ i, 0 ≤ lam i) (p : M → ℝ) (hp : ∀ h, 0 ≤ p h)
    (wstar : ℝ) (hws : ∀ i, w i ≤ wstar) (hws' : ∃ i, w i = wstar)
    (ω : ℝ → ℝ)
    (hω : ∀ t, ω t = if h : (univ.filter fun i => lam i ≤ t).Nonempty then
      (univ.filter fun i => lam i ≤ t).sup' h w else 0)
    (q : ℝ) (hq : 0 < q) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal
      (q * (t * ω t) * ((univ.filter fun h => q * (t * ω t) < p h).card : ℝ) / t) < ⊤ := by sorry

end ChoresWMMS
