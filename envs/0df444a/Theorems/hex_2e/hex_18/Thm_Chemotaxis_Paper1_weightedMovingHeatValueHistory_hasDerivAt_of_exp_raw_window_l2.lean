-- Prove2me | Theorems.hex_2e.hex_18.Thm_Chemotaxis_Paper1_weightedMovingHeatValueHistory_hasDerivAt_of_exp_raw_window_l2
-- name    : Chemotaxis.Paper1.weightedMovingHeatValueHistory_hasDerivAt_of_exp_raw_window_l2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:45:50.421837+00:00
-- url     : https://prove2.me/theorems/2e180429-92ec-51ca-b2b2-ac223298ecc5
-- title:
--   Conditional spatial differentiation of a weighted moving heat history
-- statement:
--   Let $a,r\in\mathbb R$ be time endpoints with $a<r$, let $\eta,c\in\mathbb R$ be the exponential weight parameter and moving-frame speed, and fix a spatial point $x\in\mathbb R$. Let $K\ge 0$ be a real bound. Let $f(q,y)$ and $g(q,y)$ be real-valued functions of real time $q$ and position $y$. Assume that $f$ is jointly measurable and that for every $q\in(a,r]$, the slice $f(q,\cdot)$ agrees Lebesgue almost everywhere with $F(q)$, where $F$ assigns a member of real $L^2(\mathbb R)$ to each real time. For every $q\in(a,r]$, assume that $g(q,\cdot)$ is Lebesgue almost everywhere strongly measurable and that for every $y\in\mathbb R$, $|g(q,y)|\le K$ and $f(q,y)=e^{\eta y}g(q,y)$. For elapsed time $\tau=r-q$, write $H_{\eta,c}(\tau)$ and $G_{\eta,c}(\tau)$ for the value and spatial-gradient operators of the weighted moving heat flow on the whole line. Time integrals use Lebesgue measure. Under these conditions the value history is differentiable at $x$, with
--
--   $$
--   \left.\frac{d}{dz}\int_a^r \bigl[H_{\eta,c}(r-q)f(q,\cdot)\bigr](z)\,dq\right|_{z=x}
--   =
--   \int_a^r \bigl[G_{\eta,c}(r-q)f(q,\cdot)\bigr](x)\,dq,
--   $$
--
--   where $z$ is the spatial variable of differentiation.
--
--   The identity identifies the ordinary spatial derivative of the accumulated heat value with the accumulated spatial-gradient response over the same time window.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityGradientCandidateNatural.lean, lines 756-898, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_18.hex_60.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityGradientCandidate
import Mathlib

set_option maxSynthPendingDepth 3

open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace Interval
open Chemotaxis

theorem Chemotaxis.Paper1.weightedMovingHeatValueHistory_hasDerivAt_of_exp_raw_window_l2
    {eta c a r x K : ℝ} (har : a < r) (hK : 0 ≤ K)
    {f raw : ℝ → ℝ → ℝ} {F : ℝ → WholeLineRealL2}
    (hFrep : ∀ q ∈ Set.Ioc a r,
      (((F q : WholeLineRealL2) : ℝ → ℝ) =ᵐ[volume] f q))
    (hjoint : Measurable (Function.uncurry f))
    (hraw_meas : ∀ q ∈ Set.Ioc a r,
      AEStronglyMeasurable (raw q) volume)
    (hraw_bound : ∀ q ∈ Set.Ioc a r, ∀ y, |raw q y| ≤ K)
    (hfactor : ∀ q ∈ Set.Ioc a r, ∀ y,
      f q y = Real.exp (eta * y) * raw q y) :
    HasDerivAt (weightedMovingHeatValueHistory eta c a r f)
      (weightedMovingHeatGradientHistory eta c a r f x) x := by sorry
