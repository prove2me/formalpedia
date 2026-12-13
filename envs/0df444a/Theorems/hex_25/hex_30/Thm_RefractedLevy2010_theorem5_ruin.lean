-- Prove2me | Theorems.hex_25.hex_30.Thm_RefractedLevy2010_theorem5_ruin
-- name    : RefractedLevy2010.theorem5_ruin
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T12:54:14.740545+00:00
-- url     : https://prove2.me/theorems/2530672f-f291-51d9-b4d2-ca3a24e19dcb
-- title:
--   Theorem 5(ii): undiscounted ruin probability
-- statement:
--   Let $X$ be a spectrally negative Lévy process started at zero on $(\Omega,\mathcal F,(\mathcal F_t),P)$. Assume the filtration is right-continuous and complete at zero. Fix $\delta>0$ and assume $\delta<c$ in the bounded-variation case, where $c$ is the bounded-variation drift. For real $x,b$, let $U$ be an adapted càdlàg solution, jointly measurable in time and outcome, of
--
--   $$
--   U_t=x+X_t-\delta\int_0^t{\bf1}_{\{U_s>b\}}\,ds,\quad t\ge0,
--   $$
--
--    holding simultaneously for all times almost surely. Let $W,V$ be the zero-scale functions for the original and shifted exponents. Assume $X_1$ is integrable with $m=\mathbb E X_1>\delta$ and $x,b\ge0$. Write $T_a^+=\inf\{t>0:U_t>a\}$ and $T_0^-=\inf\{t>0:U_t<0\}$, with infinite infimum for an empty set. Discounted exit expectations have zero contribution from infinite times. Define
--
--   $$
--   w(x,y)=W(x-y)+\delta\int_b^x V(x-z)W'(z-y)\,dz,\qquad k(x,y)=\begin{cases}V(x-y)&y\ge b,\\ w(x,y)&y<b.\end{cases}
--   $$
--
--    All finite interval integrals are oriented; the convolution is zero when $x<b$ since $V$ vanishes on negative arguments. Then
--
--   $$
--   P(T_0^-<\infty)=1-\frac{m-\delta}{1-\delta W(b)}w(x,0).
--   $$
-- source:
--   Kyprianou and Loeffen (2010), Refracted Lévy processes, Ann. Inst. H. Poincaré Probab. Statist. 46(1), 24–44, DOI:10.1214/08-AIHP307, https://numdam.org/item/10.1214/08-AIHP307.pdf, pp. 28.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open RefractedLevy2010
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem RefractedLevy2010.theorem5_ruin
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (δ : ℝ) (hδ : Standing X δ)
    (b x : ℝ) (U : ℝ≥0 → Ω → ℝ) (hU : IsSolution X δ b x U)
    (W V : ℝ → ℝ) (hW : IsScaleFunction X 0 W)
    (hV : IsScale (fun θ => X.ψ θ - δ*θ) 0 V)
    (hm : Integrable (X.X 1) P)
    (hprofit : δ < ∫ ω, X.X 1 ω ∂P) (hx : 0 ≤ x) (hb : 0 ≤ b) :
    exitValue P 0 (lower U 0) Set.univ =
      1 - ((∫ ω, X.X 1 ω ∂P) - δ) / (1 - δ * W b) * w W V δ b x 0 := by sorry
