-- Prove2me | Theorems.hex_42.hex_d6.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_chart
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_away_chart
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:39:40.239312+00:00
-- url     : https://prove2.me/theorems/42d62729-7640-5701-a342-ca4c6e47f041
-- title:
--   The divisor is principal on a chart after inverting one element
-- statement:
--   Let $A$ be a noetherian domain and $i_0:D_0\to\mathbb P^1_A$ a closed immersion. For the standard chart $(i,j)$ there are $a\ne0$ and $g\in A[X]$ such that, for every $A$-algebra $B$ in which $a$ is a unit, the preimage in $\operatorname{Spec}B[X]$ of the complement of $D_0$ is $D(g)$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_87.hex_e2.Def_WeilConjectures_TraceFormula_FinitenessNormalHyp

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open WeilConjectures.Etale WeilConjectures.ProjLine
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] ULift.algebra'

theorem WeilConjectures.TraceFormula.Finiteness.exists_away_chart (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0] (i j : Fin 2) (hij : i ≠ j) :
    ∃ (a : A) (_ : a ≠ 0) (g : A[X]), ∀ (B : Type) [CommRing B] [Algebra A B],
      IsUnit (algebraMap A B a) →
      (chartι (ULift.{0} ℤ) B i j hij) ⁻¹' Set.range (jB i0 B) =
        {x | g.map (algebraMap A B) ∉ x.asIdeal} := by sorry
