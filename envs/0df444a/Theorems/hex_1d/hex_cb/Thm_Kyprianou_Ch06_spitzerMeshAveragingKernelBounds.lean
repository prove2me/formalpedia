-- Prove2me | Theorems.hex_1d.hex_cb.Thm_Kyprianou_Ch06_spitzerMeshAveragingKernelBounds
-- name    : Kyprianou.Ch06.spitzerMeshAveragingKernelBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:33:27.957986+00:00
-- url     : https://prove2.me/theorems/1dcbd59c-0c2b-55a8-9848-69b06d19a099
-- title:
--   Mesh averaging reciprocal-time kernel bounds
-- statement:
--   Bound the reciprocal-square weight summed over integers whose sampled time falls inside the dyadic mesh interval.
-- source:
--   Kyprianou (2006), Exercises 6.8–6.9

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.ENNReal.Real
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
open Set
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem spitzerMeshAveragingKernelBounds (a t : Real) (ha : 0<a) (ht : 0<t) :
    let k := ∑' n : Nat, if (n+1:Real)*a≤t ∧ t≤(n+1:Real)*(2*a)
      then ENNReal.ofReal (1/(n+1:Real)^2) else 0
    k ≤ ENNReal.ofReal (4*a/t) ∧
      (2*a≤t → ENNReal.ofReal (a/(2*t))≤k) := by
  sorry
end Kyprianou.Ch06
