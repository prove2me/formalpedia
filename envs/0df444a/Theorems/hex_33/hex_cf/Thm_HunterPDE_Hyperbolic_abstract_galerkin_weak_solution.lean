-- Prove2me | Theorems.hex_33.hex_cf.Thm_HunterPDE_Hyperbolic_abstract_galerkin_weak_solution
-- name    : HunterPDE.Hyperbolic.abstract_galerkin_weak_solution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T11:33:54.136729+00:00
-- url     : https://prove2.me/theorems/33cfcb1c-cc8b-4d92-8c51-f29f4add17bc
-- title:
--   Galerkin existence of an $L^2$-in-time weak solution of an abstract second-order hyperbolic equation
-- statement:
--   Let $\mathcal V,\mathcal H$ be separable real Hilbert spaces and $\iota:\mathcal V\to\mathcal H$ a continuous injective linear map with dense range; $h\in\mathcal H$ acts on $\mathcal V$ by $v\mapsto(h,\iota v)_{\mathcal H}$. Let $T>0$ and let $A(t),A'(t)$, $t\in\mathbb R$, be continuous bilinear forms on $\mathcal V$ such that, for $t\in[0,T]$ and $x,y\in\mathcal V$,
--   $$|A(t)(x,y)|\le M\|x\|\|y\|,\quad |A'(t)(x,y)|\le M\|x\|\|y\|,\quad A(t)(x,y)=A(t)(y,x),\quad \theta\|x\|^2\le A(t)(x,x)+\lambda\|\iota x\|^2$$
--   with $\theta>0$, $t\mapsto A'(t)(x,y)$ is measurable and $A(t)(x,y)-A(s)(x,y)=\int_s^tA'(r)(x,y)\,dr$ for $s,t\in[0,T]$.
--
--   Then for every $f\in L^2(0,T;\mathcal H)$, $g\in\mathcal V$ and $h\in\mathcal H$ there exist $u\in L^2(0,T;\mathcal V)$, $u_t\in L^2(0,T;\mathcal H)$ and $u_{tt}\in L^2(0,T;\mathcal V')$ such that
--
--   1. $u_t$ is the weak time derivative of $\iota u$ on $(0,T)$, and $u_{tt}$ is the weak time derivative of $u_t$ regarded in $\mathcal V'$;
--   2. for a.e. $t\in(0,T)$ and every $v\in\mathcal V$: $\ \langle u_{tt}(t),v\rangle+A(t)(u(t),v)=(f(t),\iota v)_{\mathcal H}$;
--   3. $\iota u$ has a representative in $C([0,T];\mathcal H)$ taking the value $\iota g$ at $t=0$, and $u_t$ (in $\mathcal V'$) has a representative in $C([0,T];\mathcal V')$ taking the value $h$ at $t=0$.
--
--   This is the existence part of Theorem 7.3 obtained by the Galerkin method (Propositions 7.5-7.7): approximate solutions in finite-dimensional subspaces satisfy the uniform energy estimate, and a weakly convergent subsequence converges to a solution of the equation with the right initial data. The time continuity in the energy space is a separate step (Lemma 7.10).
--
--   **Formalization Note** The Galerkin spaces are any increasing finite-dimensional subspaces with dense union; the initial conditions are read through continuous representatives in the weaker spaces $\mathcal H$ and $\mathcal V'$.
-- source:
--   J. K. Hunter, Notes on Partial Differential Equations (UC Davis, revised 6/18/2014), Chapter 7, https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf; Section 7.3, Propositions 7.5, 7.6 and 7.7 (pp. 214-217), stated for an abstract Hilbert triple; cf. L. C. Evans, Partial Differential Equations, 2nd ed., Section 7.2.2, Theorems 1-3.

import Mathlib
import Definitions.hex_28.hex_ae.Def_HunterPDE_Hyperbolic_WeakTimeDeriv

namespace HunterPDE.Hyperbolic

open MeasureTheory Set

theorem abstract_galerkin_weak_solution {V H : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (ι : V →L[ℝ] H) (hι : Function.Injective ι) (hdense : DenseRange ι)
    (T : ℝ) (hT : 0 < T) (A A' : ℝ → V →L[ℝ] V →L[ℝ] ℝ) (M θ lam : ℝ) (hθ : 0 < θ)
    (hAM : ∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ M * ‖x‖ * ‖y‖)
    (hA'M : ∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖)
    (hsymm : ∀ t ∈ Icc 0 T, ∀ x y, A t x y = A t y x)
    (hcoer : ∀ t ∈ Icc 0 T, ∀ x, θ * ‖x‖ ^ 2 ≤ A t x x + lam * ‖ι x‖ ^ 2)
    (hmeas : ∀ x y, Measurable (fun t => A' t x y))
    (hftc : ∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y)
    (f : ℝ → H) (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) (g : V) (h : H) :
    ∃ (u : ℝ → V) (u_t : ℝ → H) (u_tt : ℝ → StrongDual ℝ V),
      MemLp u 2 (volume.restrict (Ioo 0 T)) ∧ MemLp u_t 2 (volume.restrict (Ioo 0 T)) ∧
      MemLp u_tt 2 (volume.restrict (Ioo 0 T)) ∧
      HasWeakTimeDeriv T (fun t => ι (u t)) u_t ∧
      HasWeakTimeDeriv T (fun t => (innerSL ℝ (u_t t)).comp ι) u_tt ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ v : V,
        u_tt t v + A t (u t) v = inner ℝ (f t) (ι v)) ∧
      (∃ U : ℝ → H, ContinuousOn U (Icc 0 T) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), U t = ι (u t)) ∧ U 0 = ι g) ∧
      (∃ W : ℝ → StrongDual ℝ V, ContinuousOn W (Icc 0 T) ∧
        (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), W t = (innerSL ℝ (u_t t)).comp ι) ∧
        W 0 = (innerSL ℝ h).comp ι) := by sorry

end HunterPDE.Hyperbolic
