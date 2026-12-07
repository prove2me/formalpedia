-- Prove2me | Theorems.hex_2e.hex_04.Thm_WeilConjectures_CurveTrace_Trace_Curve_zmod_raised_reduction_eq_zero
-- name    : WeilConjectures.CurveTrace.Trace.Curve.zmod_raised_reduction_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T13:54:38.187293+00:00
-- url     : https://prove2.me/theorems/2e047fc6-1a8f-5bcc-acb9-79f559b688c6
-- title:
--   For $n$ prime to $p$ and $d\neq0$ with prime-to-$p$ part $d'$, an element of $\mathbb Z/(nd')$ killed by $d$ reduces to zero in $\mathbb Z/n$
-- statement:
--   Let $p$, $d$, $n$ be natural numbers with $p$ prime, $n\ne0$ (as an instance `NeZero n`), $d\ne0$ and $n$ coprime to $p$. Let $d'$ be the prime-to-$p$ part of $d$ (`ordCompl[p] d`), so that `raisedLevel p d n` is $n\,d'$, and let $x$ be an element of $\mathbb Z/(n\,d')$ with $d\cdot x=0$.
--
--   Then the reduction of $x$ in $\mathbb Z/n$ is zero.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_4d.hex_b8.Def_WeilConjectures_CurveTrace_TraceCurveCancellation
set_option autoImplicit false

open WeilConjectures.CurveTrace.Trace.Curve
set_option Elab.async false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.CurveTrace.Trace.Curve.zmod_raised_reduction_eq_zero
    (p d n : ℕ) [Fact p.Prime] [NeZero n] (hd : d ≠ 0) (hn : n.Coprime p)
    (x : ZMod (WeilConjectures.CurveTrace.Trace.Curve.raisedLevel p d n)) (hx : d • x = 0) :
    ZMod.castHom (dvd_mul_right n (ordCompl[p] d)) (ZMod n) x = 0 := by sorry
