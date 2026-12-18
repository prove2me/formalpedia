-- Prove2me | Theorems.hex_14.hex_e6.Thm_TraceFiniteness_stablyFinite_of_separating_traces
-- name    : TraceFiniteness.stablyFinite_of_separating_traces
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T07:45:09.539896+00:00
-- url     : https://prove2.me/theorems/14e601ae-9460-586a-ac57-7b2c8792aca4
-- title:
--   Separating traces imply stable finiteness of a unital $C^*$-algebra
-- statement:
--   Let $A$ be a unital complex $C^*$-algebra. Let $(\tau_t)_{t\in T}$ be complex-linear functionals on $A$ with $\tau_t(ab)=\tau_t(ba)$ and $\operatorname{Re}\tau_t(a^*a)\ge 0$ for all $a,b\in A$ and $t\in T$. Suppose that for each nonzero $a$ some $t$ satisfies $\operatorname{Re}\tau_t(a^*a)>0$.
--
--   Then $A$ is stably finite. Explicitly, for every $n\in\mathbb N$ and $X,Y\in M_n(A)$,
--   $$XY=I_n\quad\Longrightarrow\quad YX=I_n.$$
--   In particular, one faithful positive trace suffices. No normalization is required.
-- source:
--   Bruce Blackadar, Operator Algebras, V.2.1.14, https://www.bruceblackadar.com/Mathematics/Cycr.pdf . AI-assisted Lean formalization of the tracial case, using real parts on squares and the ring-theoretic conclusion for arbitrary one-sided inverses.

import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.NoncommRing

theorem TraceFiniteness.stablyFinite_of_separating_traces {A : Type*} {ι : Type*} [CStarAlgebra A] (τ : ι → A →ₗ[ℂ] ℂ)
    (cyc : ∀ t a b, τ t (a * b) = τ t (b * a))
    (pos : ∀ t a, 0 ≤ (τ t (star a * a)).re)
    (sep : ∀ a, (∀ t, (τ t (star a * a)).re = 0) → a = 0) :
    IsStablyFiniteRing A := by sorry
