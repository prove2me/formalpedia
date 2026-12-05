-- Prove2me | Theorems.hex_29.hex_89.Thm_WeilConjectures_CurveTrace_Nonreduced_forgetSupport_bijective_of_finite_boundary
-- name    : WeilConjectures.CurveTrace.Nonreduced.forgetSupport_bijective_of_finite_boundary
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:11:35.234553+00:00
-- url     : https://prove2.me/theorems/298953bf-efc2-5302-9e94-ad0e20f1c688
-- title:
--   Forgetting supports is bijective in degree two when the boundary is finite
-- statement:
--   Let $k$ be separably closed, $j:X\to P$ an open immersion, $i:Z\to P$ a closed immersion with image the complement of $j(X)$, $c:P\to\operatorname{Spec}k$ with $ci$ finite, and $n$ such that $j^*\mu_{P,n}\to\mu_{X,n}$ is an isomorphism. Then `forgetSupport j n` $:H^2(P,j_!\mu_{X,n})\to H^2(P,\mu_{P,n})$ is bijective.
--   For an open immersion $j:X\to P$, `compactH j r` is the functor $F\mapsto H^r(P,j_!F)$; `HcTwo j n` is $H^2(P,j_!\mu_n)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.16.3, p. 220; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 59.55.2 (tag 03QP), p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2b.hex_74.Def_WeilConjectures_CurveTrace_Nonreduced_NonreducedCurveReduction

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale TopologicalSpace
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.forgetSupport_bijective_of_finite_boundary {k : Type} [Field k] [IsSepClosed k]
    {X P Z : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (i : Z ⟶ P) [IsClosedImmersion i]
    (hcompl : Set.range i.base = (Set.range j.base)ᶜ)
    (c : P ⟶ Spec (.of k)) [IsFinite (i ≫ c)] (n : ℕ) [IsIso (muRestriction j n)] :
    Function.Bijective (forgetSupport j n) := by sorry
