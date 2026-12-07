-- Prove2me | Theorems.hex_16.hex_79.Thm_WeilConjectures_CurveTrace_exists_isStrictlyLE_of_isBounded
-- name    : WeilConjectures.CurveTrace.exists_isStrictlyLE_of_isBounded
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T13:59:33.860019+00:00
-- url     : https://prove2.me/theorems/1679d304-28b8-5d4a-b362-a7ceb67de922
-- title:
--   A bounded cochain complex of modules has zero terms above some degree
-- statement:
--   Let $R$ be a ring and $C$ a cochain complex of $R$-modules indexed by $\mathbb Z$ that is bounded in the sense of `IsBounded`.
--
--   Then there is an integer $d$ such that the terms of $C$ vanish above degree $d$ (`C.IsStrictlyLE d`).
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
set_option autoImplicit false

open CategoryTheory
open WeilConjectures.CurveTrace
variable {R : Type*} [Ring R]

theorem WeilConjectures.CurveTrace.exists_isStrictlyLE_of_isBounded {C : CochainComplex (ModuleCat R) ℤ} (hC : WeilConjectures.CurveTrace.IsBounded C) :
    ∃ d : ℤ, C.IsStrictlyLE d := by sorry
