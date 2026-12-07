-- Prove2me | Theorems.hex_29.hex_f7.Thm_WeilConjectures_CurveTrace_altTrace_mappingCone_of_diagonals
-- name    : WeilConjectures.CurveTrace.altTrace_mappingCone_of_diagonals
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T13:58:58.775463+00:00
-- url     : https://prove2.me/theorems/29f7ffe6-0de0-557a-8932-e90d21740c6a
-- title:
--   The alternating trace of an endomorphism of the mapping cone of a map of bounded complexes of finite projective modules with diagonal components $a$ and $b$ is the trace of $b$ minus the trace of $a$
-- statement:
--   Let $R$ be a ring, $K$ and $L$ cochain complexes of $R$-modules, indexed by $\mathbb Z$, whose terms are all finite and projective, $f\colon K\to L$ a morphism, $u$ an endomorphism of the mapping cone of $f$, and $a$, $b$ endomorphisms of $K$ and $L$. Suppose $u$ has diagonal components $a$ and $b$ in the sense of `ConeMapDiagonals f f u a b`, and that $K$ and $L$ are bounded (`IsBounded`).
--
--   Then the alternating traces in the trace quotient of $R$ satisfy `altTrace u = altTrace b - altTrace a`.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_70.hex_5e.Def_WeilConjectures_CurveTrace_PerfectAlt
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_0f.hex_cb.Def_WeilConjectures_CurveTrace_PerfectConeDiagonalTrace
import Definitions.hex_86.hex_0e.Def_WeilConjectures_CurveTrace_PerfectConeMapDiagonals
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.coneDiagonalTraceFinite
attribute [local instance] WeilConjectures.CurveTrace.coneDiagonalTraceProjective

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CochainComplex HomologicalComplex
open WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type*} [Ring R] {K L : CochainComplex (ModuleCat R) ℤ}
  {f : K ⟶ L} {u : End (mappingCone f)} {a : End K} {b : End L}
  [∀ q, Module.Finite R (K.X q)] [∀ q, Module.Projective R (K.X q)]
  [∀ q, Module.Finite R (L.X q)] [∀ q, Module.Projective R (L.X q)]

theorem WeilConjectures.CurveTrace.altTrace_mappingCone_of_diagonals (h : WeilConjectures.CurveTrace.ConeMapDiagonals f f u a b)
    (hK : WeilConjectures.CurveTrace.IsBounded K) (hL : WeilConjectures.CurveTrace.IsBounded L) : WeilConjectures.CurveTrace.altTrace u = WeilConjectures.CurveTrace.altTrace b - WeilConjectures.CurveTrace.altTrace a := by sorry
