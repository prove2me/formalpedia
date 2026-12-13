-- Prove2me | Theorems.hex_0f.hex_2d.Thm_RefractedLevy2010_prop18
-- name    : RefractedLevy2010.prop18
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T12:58:50.783559+00:00
-- url     : https://prove2.me/theorems/0f2deb30-0eb8-534f-845d-780e802c78e7
-- title:
--   Proposition 18: bounded-variation two-sided resolvent
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Let $q\ge0$. Let $W$ and $V$ be the $q$-scale functions of $X$ and of the drift-shifted exponent $\psi(\theta)-\delta\theta$, respectively. Write $T_a^+=\inf\{t>0:U_t>a\}$ and $T_0^-=\inf\{t>0:U_t<0\}$, with infinite infimum for an empty set. Discounted exit expectations have zero contribution from infinite times. Define
--
--   $$
--   w(x,y)=W(x-y)+\delta\int_b^x V(x-z)W'(z-y)\,dz,\qquad k(x,y)=\begin{cases}V(x-y)&y\ge b,\\ w(x,y)&y<b.\end{cases}
--   $$
--
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. For a killing time $T$ and a Borel set $B$, let $R_T(B)=\mathbb E[\int_0^\infty e^{-qt}{\bf1}_{\{U_t\in B,\ t<T\}}dt]$. A density assertion means the indicated real function is measurable, nonnegative almost everywhere and $R_T(B)=\int_B f(y)\,dy$ for every Borel $B$, interpreted as a nonnegative extended integral. For $a>0$ and $0\le x,b\le a$, the density of the resolvent killed at $T_0^-\wedge T_a^+$ is zero outside $[0,a]$ and on $[0,a]$ equals
--
--   $$
--   \frac{w(x,0)}{w(a,0)}k(a,y)-k(x,y).
--   $$
--
--    In addition, $X$ has bounded variation.
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Ann. Inst. H. Poincaré Probab. Statist. 46(1), 24–44, DOI:10.1214/08-AIHP307, https://numdam.org/item/10.1214/08-AIHP307.pdf, pp. 34–36.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.prop18
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (hBV : X.BoundedVariation)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (q : ℝ) (hq : 0 ≤ q)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) q V)
    (a : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hb : 0 ≤ b) (hba : b ≤ a) :
    HasDensity P U q (fun ω => min (lower U 0 ω) (upper U a ω))
      (bandDensity W V δ b a x) := by sorry
