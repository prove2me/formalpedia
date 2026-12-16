-- Prove2me | Theorems.hex_21.hex_25.Thm_Chemotaxis_HigherDim_Existence_evolution_classical_equation
-- name    : Chemotaxis.HigherDim.Existence.evolution_classical_equation
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:23:39.957726+00:00
-- url     : https://prove2.me/theorems/2125ee28-84c8-54d9-b3ab-52f181b616ca
-- title:
--   Conditional classical equation for the forced Neumann heat evolution
-- statement:
--   Let $n$ be a positive integer and let $\Omega\subset\mathbb R^n$ be a bounded connected open set with smooth boundary. Assume that the global smooth defining function $\phi$ satisfies $\Omega=\{\phi<0\}$ and $\nabla\phi\ne0$ on $\{\phi=0\}$. Write $X=C_b(\overline\Omega)$ for the real Banach space of bounded continuous functions on the closure with the supremum norm. The result is conditional on a given homogeneous Neumann heat operator family $H(r)$ on $X$, with bounded operator derivative $H'(r)$ for positive elapsed time $r$, and on the forcing regularity below. The Neumann condition is zero outward normal derivative on $\partial\Omega$.
--
--   Let $a<b$ be real times and let $0<\theta<1$ be the spatial Hölder exponent. Take initial data $h\in X$ at time $a$ and a forcing $F$ from $\mathbb R$ to $X$. Assume that $F$ is continuous on $[a,b]$ in $X$, that each $F(t)$ on this interval has finite spatial $\theta$-Hölder seminorm, and that $F(s)-F(t)$ tends to zero in the spatial $\theta$-Hölder norm as $s$ tends to $t$ within $[a,b]$. This norm combines the spatial supremum norm and the supremum of absolute difference quotients with distance raised to the power $\theta$.
--
--   For time $t$ in the interval, let $U(t)=H(t-a)h+\int_a^t H(t-s)F(s)\,ds$ be the inhomogeneous evolution, where $s$ is the integration time. For every $a<t<b$ the following hold.
--
--   1. The map $U$ is differentiable at $t$ in $X$, with derivative
--   $$
--   U'(t)=H'(t-a)h+F(t)+\int_{(a,t)}H'(t-s)F(s)\,ds.
--   $$
--   2. For every spatial point $x\in\overline\Omega$,
--   $$
--   U'(t)(x)=\Delta_{\overline\Omega}U(t)(x)+F(t)(x).
--   $$
--   Here $\Delta_{\overline\Omega}$ is the trace in the Euclidean coordinate directions of the second spatial derivative taken within the closure.
--
--   This identifies the time derivative in the supremum norm and gives its pointwise heat equation even at boundary points, with spatial differentiation taken within the closure.
-- source:
--   Chemotaxis/HigherDim/Existence/Duhamel.lean, lines 2877-3008, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_67.hex_87.Def_Chemotaxis_HigherDim_Existence_Duhamel
import Mathlib

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology
open Chemotaxis
open Chemotaxis.HigherDim
open Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}

theorem Chemotaxis.HigherDim.Existence.evolution_classical_equation
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {a b θ : ℝ} (hab : a < b) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    ∀ t ∈ Ioo a b,
      HasDerivAt (evolutionFrom H a h F)
        (evolutionDerivative H a h F t) t ∧
      ∀ x ∈ closure Ω,
        ambient Ω (evolutionDerivative H a h F t) x =
          heatLaplacian Ω (ambient Ω (evolutionFrom H a h F t)) x +
            ambient Ω (F t) x := by sorry
