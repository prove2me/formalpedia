-- Prove2me | Theorems.hex_1b.hex_54.Thm_UnknownLoads_Refined_poisson_points_generic
-- name    : UnknownLoads.Refined.poisson_points_generic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:34:36.767665+00:00
-- url     : https://prove2.me/theorems/1b549590-80d9-5339-bc1d-36f728373a03
-- title:
--   Points of independent Poisson drivers are rationally generic
-- statement:
--   Consider the primitives of the coupled construction: independent unit-rate Poisson processes $\mathcal N_0,\mathcal N_1,\mathcal N_2,\dots$ For $c\ge1$ and $j\ge1$ let
--
--   $$
--   y_{c,j}=\inf\{x\ge0:\ \mathcal N_c(x)\ge j\}
--   $$
--
--   be the $j$-th point of $\mathcal N_c$, and for $n\in\mathbb N$ and $k\in\mathbb N$ let
--
--   $$
--   \tau_{n,k}=\inf\{t\in[0,T]:\ \mathcal N^\lambda_n(t)\ge k\},\qquad \mathcal N^\lambda_n(t)=\mathcal N_0\Big(n\int_0^t\lambda(s)\,ds\Big),
--   $$
--
--   be the $k$-th arrival epoch of the $n$-th system on $[0,T]$ (with $\inf\emptyset=0$). Then, almost surely, for every $n$ the points of the departure drivers are rationally independent modulo the arrival epochs: if $l=(l_{c,j})$ is a finitely supported, nonzero family of rationals indexed by pairs $(c,j)$ with $c,j\ge1$ such that each point $y_{c,j}$ with $l_{c,j}\neq0$ exists ($\mathcal N_c$ reaches level $j$), then
--
--   $$
--   \sum_{c,j} l_{c,j}\,y_{c,j}\ \notin\ \operatorname{span}_{\mathbb Q}\{\mu\,\tau_{n,k}:\ k\in\mathbb N\}.
--   $$
--
--   This genericity is what rules out simultaneous events in the coupled construction: the clocks $n\int_0^t\mu i\,[q_n(s,i)-q_n(s,i+1)]\,ds$ are piecewise linear with integer slopes and kinks at earlier event epochs, so a coincidence of two events would produce a nontrivial rational relation of the above form.
--
--   **Formalization Note** The span is a $\mathbb Q$-submodule of $\mathbb R$; the points and epochs are written as `sInf` of the corresponding level sets, and the existence condition is $\exists x\ge0,\ j\le\mathcal N_c(x)$.
-- source:
--   Goldsztajn, Borst, van Leeuwaarden, Learning and balancing unknown loads in large-scale systems, arXiv:2012.10142v3, Section 5.1.1, pp. 22-25 (coupled construction; events of the construction are simple with probability one, part of the set Gamma_0 of Proposition 7, pp. 27-28). Auxiliary genericity property of independent Poisson processes used to prove that events are simple.

import Mathlib
import Definitions.hex_96.hex_3f.Def_BesbesZeevi_Parametric_PoissonProcess
import Definitions.hex_d2.hex_27.Def_UnknownLoads_Refined_Load
import Definitions.hex_8d.hex_66.Def_UnknownLoads_Refined_Construction

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace UnknownLoads.Refined

theorem poisson_points_generic (D : LoadData) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (prim : Primitives D Ω P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ l : (ℕ × ℕ) →₀ ℚ, l ≠ 0 →
      (∀ p ∈ l.support, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ ∃ x : ℝ, 0 ≤ x ∧ p.2 ≤ (prim.N p.1).count x ω) →
      (∑ p ∈ l.support, (l p : ℝ) * sInf {x : ℝ | 0 ≤ x ∧ p.2 ≤ (prim.N p.1).count x ω}) ∉
        Submodule.span ℚ (Set.range fun k : ℕ =>
          D.mu * sInf {t : ℝ | t ∈ Icc 0 D.T ∧ k ≤ prim.arrivals n ω t}) := by sorry

end UnknownLoads.Refined
