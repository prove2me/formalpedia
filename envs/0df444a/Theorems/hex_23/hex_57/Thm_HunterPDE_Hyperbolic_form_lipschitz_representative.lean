-- Prove2me | Theorems.hex_23.hex_57.Thm_HunterPDE_Hyperbolic_form_lipschitz_representative
-- name    : HunterPDE.Hyperbolic.form_lipschitz_representative
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T11:33:51.758319+00:00
-- url     : https://prove2.me/theorems/23570b84-bd00-475f-9def-d641bb195418
-- title:
--   Under Assumption 7.1 the bilinear forms $a(\cdot,\cdot;t)$, $a_t(\cdot,\cdot;t)$ admit a Lipschitz-in-time, uniformly bounded, symmetric, coercive representative
-- statement:
--   Let $\Omega\subset\mathbb R^n$ and $T$ satisfy Assumption 7.1 (so $\Omega$ is bounded and open, $T>0$, the coefficients $a^{ij},c$ and their weak time derivatives $a^{ij}_t,c_t$ are in $L^\infty(\Omega\times(0,T))$, $a^{ij}=a^{ji}$ and $\sum_{i,j}a^{ij}\xi_i\xi_j\ge\theta_0|\xi|^2$ a.e.). Let $a(u,v;t)$ be the form (7.6) on $H^1_0(\Omega)$ and $a_t(u,v;t)$ the same form built from $a^{ij}_t, c_t$.
--
--   Then there are families of continuous bilinear forms $A(t), A'(t)$ on $H^1_0(\Omega)$, $t\in\mathbb R$, and constants $M$, $\theta>0$, $\lambda$ such that
--
--   1. $|A(t)(x,y)|\le M\|x\|_{H^1_0}\|y\|_{H^1_0}$ and $|A'(t)(x,y)|\le M\|x\|_{H^1_0}\|y\|_{H^1_0}$ for $t\in[0,T]$;
--   2. $A(t)$ is symmetric for $t\in[0,T]$;
--   3. (Gårding) $\theta\|x\|_{H^1_0}^2\le A(t)(x,x)+\lambda\|x\|_{L^2}^2$ for $t\in[0,T]$;
--   4. $t\mapsto A'(t)(x,y)$ is measurable for all $x,y$, and for all $s,t\in[0,T]$
--   $$A(t)(x,y)-A(s)(x,y)=\int_s^t A'(r)(x,y)\,dr;$$
--   5. for almost every $t\in(0,T)$ and all $x,y\in H^1_0(\Omega)$: $a(x,y;t)=A(t)(x,y)$ and $a_t(x,y;t)=A'(t)(x,y)$.
--
--   In words: the form $a(\cdot,\cdot;t)$ agrees for a.e. $t$ with a family that is Lipschitz in time with derivative $a_t$, and which satisfies the boundedness and coercivity estimates (7.7) at every time. This is the precise sense in which (7.7) and the time regularity of $a$ follow from Assumption 7.1, and it is the interface used by the abstract existence and energy arguments of Chapter 7.
--
--   **Formalization Note** The bounds are stated pointwise ($|A(t)(x,y)|\le M\|x\|\|y\|$) rather than with the operator norm of the bilinear map.
-- source:
--   J. K. Hunter, Notes on Partial Differential Equations (UC Davis, revised 6/18/2014), Chapter 7, https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf; Assumption 7.1, the form (7.6) and the consequences (7.7), p. 213 (statement of the estimates (7.7) under Assumption 7.1).

import Mathlib
import Definitions.hex_a8.hex_2e.Def_HunterPDE_Hyperbolic_H10
import Definitions.hex_28.hex_ae.Def_HunterPDE_Hyperbolic_WeakTimeDeriv
import Definitions.hex_9b.hex_46.Def_HunterPDE_Hyperbolic_WaveOperator

namespace HunterPDE.Hyperbolic

open MeasureTheory Set

theorem form_lipschitz_representative {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (T : ℝ)
    (P : Coeffs n) (hA : Assumption71 Ω T P) :
    ∃ (A A' : ℝ → H10 n Ω →L[ℝ] H10 n Ω →L[ℝ] ℝ) (M θ lam : ℝ), 0 < θ ∧
      (∀ t ∈ Icc 0 T, ∀ x y, |A t x y| ≤ M * ‖x‖ * ‖y‖) ∧
      (∀ t ∈ Icc 0 T, ∀ x y, |A' t x y| ≤ M * ‖x‖ * ‖y‖) ∧
      (∀ t ∈ Icc 0 T, ∀ x y, A t x y = A t y x) ∧
      (∀ t ∈ Icc 0 T, ∀ x, θ * ‖x‖ ^ 2 ≤ A t x x + lam * ‖toL2 n Ω x‖ ^ 2) ∧
      (∀ x y, Measurable (fun t => A' t x y)) ∧
      (∀ x y, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, A t x y - A s x y = ∫ r in s..t, A' r x y) ∧
      (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ x y,
        form P x y t = A t x y ∧ form_t P x y t = A' t x y) := by sorry

end HunterPDE.Hyperbolic
