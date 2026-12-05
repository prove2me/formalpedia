-- Prove2me | Theorems.hex_07.hex_23.Thm_WeilConjectures_Etale_isIso_higherDirectImageBaseChange_of_chart_of_isClosedImmersion
-- name    : WeilConjectures.Etale.isIso_higherDirectImageBaseChange_of_chart_of_isClosedImmersion
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T23:09:15.962352+00:00
-- url     : https://prove2.me/theorems/0723cba8-e9f8-5aaf-b368-49c87ed30a71
-- title:
--   Proper base change at a closed point for a chart of a locally projective morphism
-- statement:
--   Let $K$, $L$ be perfect fields, $\bar f:P\to S$ quasi-compact and quasi-separated, $u:\operatorname{Spec}A\to S$ an open immersion with $A$ of finite type over $K$ over which $\bar f$ is a closed subscheme of $\mathbb P^N_A$, $g_0:\operatorname{Spec}B\to\operatorname{Spec}A$ a closed immersion with $B$ of finite type over $L$, and $f':P'\to\operatorname{Spec}B$ closed in $\mathbb P^{N'}_B$ forming a cartesian square. For every torsion sheaf $G$ on $P$ and $q\in\mathbb N$, the base change map for the composite cartesian square is an isomorphism.
--   `higherDirectImageBaseChange h q G` is the base change map $g^*R^qf_*G\to R^qf'_*g'^*G$ for a cartesian square $h$.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), Chapter I, Theorem 6.1 and remark 6.1′, pp. 61–63; Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), Chapter I, 8.7 (1), pp. 91–92. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2e.hex_c8.Def_WeilConjectures_TraceFormula_ProjPNSetup

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MvPolynomial.gradedAlgebra

theorem WeilConjectures.Etale.isIso_higherDirectImageBaseChange_of_chart_of_isClosedImmersion
    (K L : Type) [fieldK : Field K] [perfectK : PerfectField K] [fieldL : Field L]
    [perfectL : PerfectField L]
    {A B : Type} [ringA : CommRing A] [ringB : CommRing B] [algKA : Algebra K A]
    [algLB : Algebra L B] [finTypeA : Algebra.FiniteType K A] [finTypeB : Algebra.FiniteType L B]
    {S P P' : Scheme.{0}} (fbar : P ⟶ S) [qcF : QuasiCompact fbar] [qsF : QuasiSeparated fbar]
    (u : Spec (.of A) ⟶ S) [openU : IsOpenImmersion u]
    (N : ℕ) (j : pullback fbar u ⟶ PS A N) [closedJ : IsClosedImmersion j]
    (hj : j ≫ ProjSpace.π A N = pullback.snd fbar u)
    {g₀ : Spec (.of B) ⟶ Spec (.of A)} [closedG : IsClosedImmersion g₀]
    (f' : P' ⟶ Spec (.of B)) [qcF' : QuasiCompact f'] [qsF' : QuasiSeparated f']
    {g'' : P' ⟶ pullback fbar u} (h₀ : IsPullback g'' f' (pullback.snd fbar u) g₀)
    (N' : ℕ) (j' : P' ⟶ PS B N') [closedJ' : IsClosedImmersion j']
    (hj' : j' ≫ ProjSpace.π B N' = f')
    (G : SmallEtaleAbelianSheaf P) (hG : HenselPair.IsTorsionSheaf G) (q : ℕ) :
    IsIso (higherDirectImageBaseChange (h₀.paste_horiz (IsPullback.of_hasPullback fbar u)) q G) := by sorry
