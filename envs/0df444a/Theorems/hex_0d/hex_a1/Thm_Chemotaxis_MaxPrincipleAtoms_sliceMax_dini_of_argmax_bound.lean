-- Prove2me | Theorems.hex_0d.hex_a1.Thm_Chemotaxis_MaxPrincipleAtoms_sliceMax_dini_of_argmax_bound
-- name    : Chemotaxis.MaxPrincipleAtoms.sliceMax_dini_of_argmax_bound
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:45:32.145043+00:00
-- url     : https://prove2.me/theorems/0da114ac-258c-5923-a43f-457d6a55faa2
-- title:
--   Conditional lower right Dini derivative bound for the maximum over the unit interval of a family of functions
-- statement:
--   Let $a,b\in\mathbb R$, let $K\in\mathbb R$ be a constant and let $F:\mathbb R\times\mathbb R\to\mathbb R$ be a function of a parameter $s$ and a space variable $y$. Define the maximum function
--   $$
--   M(t)=\sup_{y\in[0,1]}F(t,y).
--   $$
--   Write $\partial_sF(s,y)$ for the derivative of $r\mapsto F(r,y)$ at $s$. At the endpoints $s=a$ and $s=b$ this is the ordinary two-sided derivative on $\mathbb R$, taken to be $0$ where it does not exist. Assume the following.
--
--   1. $F$ is continuous on $[a,b]\times[0,1]$. For every $y\in[0,1]$ the function $r\mapsto F(r,y)$ is continuous on $[a,b]$ and differentiable at every $s\in(a,b)$.
--
--   2. $M$ is continuous on $[a,b]$.
--
--   3. The function $(s,y)\mapsto\partial_sF(s,y)$ is continuous on $[a,b]\times[0,1]$.
--
--   4. Whenever $s\in[a,b]$ and $y\in[0,1]$ satisfy $F(s,y)=M(s)$, one has $\partial_sF(s,y)\le K\,M(s)$.
--
--   Then for every $x\in[a,b)$ and every real number $r$ with $K\,M(x)<r$, the inequality
--   $$
--   \frac{M(z)-M(x)}{z-x}<r
--   $$
--   holds for points $z>x$ arbitrarily close to $x$. That is, for every $\delta>0$ there is $z\in(x,x+\delta)$ at which it holds. Equivalently, the lower right Dini derivative of $M$ at $x$ satisfies
--   $$
--   \liminf_{z\downarrow x}\frac{M(z)-M(x)}{z-x}\le K\,M(x).
--   $$
--
--   The result is an abstract lemma on a family of continuous functions and involves no differential equation. It transfers a bound on the parameter derivative at the maximizing points of each slice, namely $\partial_sF\le K\,M$, to a bound on the lower right Dini derivative of the maximum function $M$ itself, which is in general not differentiable.
-- source:
--   Chemotaxis/Paper2/IntervalDomainSliceMaxDini.lean, lines 70-165, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

open Set Filter Topology

theorem Chemotaxis.MaxPrincipleAtoms.sliceMax_dini_of_argmax_bound
    {F : ℝ → ℝ → ℝ} {a b Kp : ℝ}
    (hF : ContinuousOn (Function.uncurry F)
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1))
    (hslice_cont : ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ContinuousOn (fun r => F r y) (Set.Icc a b))
    (hslice_diff : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Ioo a b,
      HasDerivAt (fun r => F r y) (deriv (fun r => F r y) s) s)
    (hM_cont : ContinuousOn (fun t => sSup (F t '' Set.Icc (0 : ℝ) 1))
      (Set.Icc a b))
    (hdF_cont : ContinuousOn
      (Function.uncurry (fun s y => deriv (fun r => F r y) s))
      (Set.Icc a b ×ˢ Set.Icc (0 : ℝ) 1))
    (hbound : ∀ s ∈ Set.Icc a b, ∀ xs ∈ Set.Icc (0 : ℝ) 1,
      F s xs = sSup (F s '' Set.Icc (0 : ℝ) 1) →
      deriv (fun r => F r xs) s ≤ Kp * sSup (F s '' Set.Icc (0 : ℝ) 1)) :
    ∀ x ∈ Set.Ico a b, ∀ r : ℝ,
      Kp * sSup (F x '' Set.Icc (0:ℝ) 1) < r →
      ∃ᶠ z in nhdsWithin x (Set.Ioi x),
        (z - x)⁻¹ * (sSup (F z '' Set.Icc (0:ℝ) 1)
          - sSup (F x '' Set.Icc (0:ℝ) 1)) < r := by sorry
