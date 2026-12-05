-- Prove2me | Theorems.hex_37.hex_6c.Thm_WeilConjectures_CurveTrace_Nonreduced_compactH_curve_vanishing_of_nsmul_zero
-- name    : WeilConjectures.CurveTrace.Nonreduced.compactH_curve_vanishing_of_nsmul_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:50:43.891967+00:00
-- url     : https://prove2.me/theorems/376cf5ca-a3ca-5626-be35-14c768ad52d8
-- title:
--   Vanishing of compactly supported cohomology of a curve above twice its dimension
-- statement:
--   Let $K$ be algebraically closed, $j:U\to P$ an open immersion with $g:P\to\operatorname{Spec}K$ proper, $d\le1$ with $\dim U\le d$, $n$ invertible in $K$, $F$ a sheaf on $U$ with $nF=0$, and $r>2d$. Then $H^r(P,j_!F)=0$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.95.8 (tag 0F0X), p. 199; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.73.2 (tag 03SA), p. 122; Freitag–Kiehl, Étale Cohomology and the Weil Conjecture (Springer 1988), Chapter I, Theorem 8.8, p. 94. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.compactH_curve_vanishing_of_nsmul_zero
    {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (g : P ⟶ Spec (.of K)) [IsProper g]
    (d : ℕ) (hd1 : d ≤ 1) (hd : topologicalKrullDim U ≤ d)
    (n : ℕ) (hn : (n : K) ≠ 0) (F : SmallEtaleAbelianSheaf U)
    (hN : n • 𝟙 F = 0) (r : ℕ) (hr : 2 * d < r) :
    Subsingleton (SmallEtaleCohomology P ((shriek j).obj F) r) := by sorry
