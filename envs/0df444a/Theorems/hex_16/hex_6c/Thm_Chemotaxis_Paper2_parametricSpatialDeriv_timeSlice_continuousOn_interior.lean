-- Prove2me | Theorems.hex_16.hex_6c.Thm_Chemotaxis_Paper2_parametricSpatialDeriv_timeSlice_continuousOn_interior
-- name    : Chemotaxis.Paper2.parametricSpatialDeriv_timeSlice_continuousOn_interior
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:45:33.864954+00:00
-- url     : https://prove2.me/theorems/166cbd65-3530-5e44-ac04-11aa65d26923
-- title:
--   Conditional time continuity of the spatial derivative at an interior point
-- statement:
--   Let $I\subseteq\mathbb R$ be any set of times and let $f(t,y)$ be a real-valued function of real time $t$ and real spatial coordinate $y$. Assume that $f$ is jointly continuous on $I\times[0,1]$ and that for every $t\in I$ the spatial slice $f(t,\cdot)$ is differentiable on $(0,1)$. Let $K\ge 0$ and $\theta>0$ be real constants. Assume that for every $t\in I$ and all $z,w\in(0,1)$ the spatial derivatives satisfy $|\partial_y f(t,z)-\partial_y f(t,w)|\le K|z-w|^{\theta}$, so the same spatial Hölder bound holds at every time in $I$. Under these conditions, for each fixed $x\in(0,1)$,
--
--   $$
--   t\longmapsto\partial_y f(t,x)\quad\text{is continuous on }I.
--   $$
--
--   Here $\partial_y f(t,x)$ denotes the derivative of the spatial slice at $x$, and continuity on $I$ is relative to the topology inherited from $\mathbb R$.
--
--   The result gives continuity in time of the spatial derivative at each fixed interior point from joint continuity of the original function and uniform spatial control of the derivatives.
-- source:
--   Chemotaxis/Paper2/IntervalParametricSpatialDerivativeContinuity.lean, lines 19-158, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option maxSynthPendingDepth 3

open Set Topology
open scoped Topology

theorem Chemotaxis.Paper2.parametricSpatialDeriv_timeSlice_continuousOn_interior
    {f : ℝ → ℝ → ℝ} {I : Set ℝ} {K theta x : ℝ}
    (hK : 0 ≤ K) (htheta : 0 < theta)
    (hjoint : ContinuousOn (Function.uncurry f)
      (I ×ˢ Set.Icc (0 : ℝ) 1))
    (hslice_diff : ∀ t ∈ I,
      DifferentiableOn ℝ (f t) (Set.Ioo (0 : ℝ) 1))
    (hholder : ∀ t ∈ I, ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      ∀ w ∈ Set.Ioo (0 : ℝ) 1,
        |deriv (f t) z - deriv (f t) w| ≤ K * |z - w| ^ theta)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (fun t ↦ deriv (f t) x) I := by sorry
