-- Prove2me | Theorems.hex_34.hex_31.Thm_WeilConjectures_CurveTrace_IntegralFrameTrace_antipode_symm_coeff
-- name    : WeilConjectures.CurveTrace.IntegralFrameTrace.antipode_symm_coeff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T13:53:48.327912+00:00
-- url     : https://prove2.me/theorems/34314d5b-c8fc-5990-96bf-11393de3766a
-- title:
--   The coefficient at $g$ of the inverse antipode of an element of a group algebra is its coefficient at $g^{-1}$
-- statement:
--   Let $k$ be a commutative ring, $G$ a group, $a$ an element of the group algebra $k[G]$ and $g\in G$. Let `GroupRingOpposite.antipode k G` be the ring isomorphism from the opposite of $k[G]$ to $k[G]$ induced by inversion in $G$.
--
--   Then the coefficient at $g$ of the element of $k[G]$ underlying the image of $a$ under the inverse of the antipode is the coefficient of $a$ at $g^{-1}$.
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Algebra.MonoidAlgebra.Opposite
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Finiteness.Projective
import Definitions.hex_81.hex_38.Def_WeilConjectures_CurveTrace_PerfectGroupRingOpposite
import Definitions.hex_20.hex_3d.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameAntipode
set_option autoImplicit false

attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.antipodeRegularFinite
attribute [local instance] WeilConjectures.CurveTrace.IntegralFrameTrace.antipodeRegularFree

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped BigOperators
open WeilConjectures.CurveTrace.IntegralFrameTrace
variable (k G : Type) [CommRing k] [Group G] [Fintype G]
omit [Fintype G]

theorem WeilConjectures.CurveTrace.IntegralFrameTrace.antipode_symm_coeff (a : MonoidAlgebra k G) (g : G) :
    (MulOpposite.unop ((WeilConjectures.CurveTrace.GroupRingOpposite.antipode k G).symm a)).coeff g =
      a.coeff g⁻¹ := by sorry
