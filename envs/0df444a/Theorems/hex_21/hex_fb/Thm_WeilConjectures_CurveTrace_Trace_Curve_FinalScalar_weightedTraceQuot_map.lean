-- Prove2me | Theorems.hex_21.hex_fb.Thm_WeilConjectures_CurveTrace_Trace_Curve_FinalScalar_weightedTraceQuot_map
-- name    : WeilConjectures.CurveTrace.Trace.Curve.FinalScalar.weightedTraceQuot_map
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-07T13:54:09.999427+00:00
-- url     : https://prove2.me/theorems/21fb45c8-28c1-5b54-aa96-f1224a65e889
-- title:
--   The weighted trace on the trace quotient of a group algebra of a finite group is compatible with a ring homomorphism of the coefficients
-- statement:
--   Let $A$ and $B$ be commutative rings, $G$ a finite group (a group with a `Fintype` structure), $\varphi\colon A\to B$ a ring homomorphism, $g\in G$, and $x$ an element of the trace quotient $A[G]/[A[G],A[G]]$. For a commutative ring $k$, `IntegralFrameTrace.weightedTraceQuot k G g` is the additive map from the trace quotient of $k[G]$ to $k$ induced by `regularWeight k G g`.
--
--   Then $\varphi$ applied to `weightedTraceQuot A G g` of $x$ equals `weightedTraceQuot B G g` of the image of $x$ under the map of trace quotients induced by $\varphi$ on group algebras (`traceQuotMap`).
-- source:
--   Auxiliary statement of this formalization (standard algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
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
import Definitions.hex_b4.hex_c8.Def_WeilConjectures_CurveTrace_PerfectCommutator
import Definitions.hex_b4.hex_55.Def_WeilConjectures_CurveTrace_PerfectParallelIntegralFrameCharacters
import Definitions.hex_e0.hex_c4.Def_WeilConjectures_CurveTrace_PerfectTraceQuotMap
set_option autoImplicit false

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 400000
open scoped BigOperators
open WeilConjectures.CurveTrace
variable {A B : Type*} [CommRing A] [CommRing B]
  (G : Type*) [Group G] [Fintype G]

theorem WeilConjectures.CurveTrace.Trace.Curve.FinalScalar.weightedTraceQuot_map (φ : A →+* B) (g : G)
    (x : WeilConjectures.CurveTrace.TraceQuot (R := MonoidAlgebra A G)) :
    φ (WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot A G g x) =
      WeilConjectures.CurveTrace.IntegralFrameTrace.weightedTraceQuot B G g
        (WeilConjectures.CurveTrace.traceQuotMap (MonoidAlgebra.mapRingHom G φ) x) := by sorry
