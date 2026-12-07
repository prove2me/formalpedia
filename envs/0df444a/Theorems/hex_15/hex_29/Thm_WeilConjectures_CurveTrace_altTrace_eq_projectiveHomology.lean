-- Prove2me | Theorems.hex_15.hex_29.Thm_WeilConjectures_CurveTrace_altTrace_eq_projectiveHomology
-- name    : WeilConjectures.CurveTrace.altTrace_eq_projectiveHomology
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T14:53:15.003845+00:00
-- url     : https://prove2.me/theorems/152909c7-bb01-550d-a929-03e1463504e0
-- title:
--   For a bounded complex of finite projective modules with finite projective cohomology, the alternating trace of an endomorphism is the alternating sum of its traces on cohomology
-- statement:
--   Let $R$ be a ring and $C$ a cochain complex of $R$-modules indexed by $\mathbb Z$ which is bounded (`CurveTrace.IsBounded`), whose terms are finite and projective and whose cohomology modules are finite and projective. Let $\varphi\colon C\to C$ be a morphism of complexes.
--
--   Then
--   $$\texttt{altTrace}(\varphi)=\sum_{q\in\mathbb Z}(-1)^q\,\texttt{hsTrace}\bigl(H^q(\varphi)\bigr)$$
--   in the trace quotient of $R$ (a finite sum, written as a finitely supported sum `∑ᶠ`), where `hsTrace` is the Hattori–Stallings trace `CurveTrace.hsTrace`.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Finset.Max
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_8f.hex_0f.Def_WeilConjectures_CurveTrace_PerfectProjectiveHomology
import Definitions.hex_46.hex_81.Def_WeilConjectures_CurveTrace_PerfectTrace
set_option autoImplicit false

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type*} [Ring R] (C : CochainComplex (ModuleCat R) ℤ)
  [∀ q, Module.Projective R (C.X q)] [∀ q, Module.Projective R (C.homology q)]
variable (e : HomotopyEquiv (WeilConjectures.CurveTrace.projectiveHomologyComplex C) C)
  (he : e.hom = WeilConjectures.CurveTrace.projectiveHomologyInclusion C)
variable [∀ q, Module.Finite R (C.X q)] [∀ q, Module.Finite R (C.homology q)]

theorem WeilConjectures.CurveTrace.altTrace_eq_projectiveHomology (hC : WeilConjectures.CurveTrace.IsBounded C) (φ : C ⟶ C) :
    WeilConjectures.CurveTrace.altTrace φ = ∑ᶠ q : ℤ, (q.negOnePow : ℤ) • WeilConjectures.CurveTrace.hsTrace (homologyMap φ q).hom := by sorry
