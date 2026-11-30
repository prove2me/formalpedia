-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.multipliable_jacobi_even_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T21:51:07.164603+00:00
-- url     : https://prove2.me/submissions/592cae6e-c245-4d19-b052-66a307ff3baf

import Definitions.hex_17.hex_5b.Def_QEC_Coding_ExpanderCodes_FourSquareTheta
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Definitions.hex_7f.hex_ac.Def_QEC_Coding_ExpanderCodes_JacobiThetaProduct
section
namespace QEC.Coding.TannerLiftedProduct
open Filter PowerSeries
open scoped PowerSeries.WithPiTopology Topology
private theorem tendsto_order_X_pow_two_mul_succ :
    Filter.Tendsto
      (fun n : ℕ => ((PowerSeries.X : ℚ⟦X⟧) ^ (2 * (n + 1))).order)
      Filter.atTop (nhds ⊤) := by
  refine ENat.tendsto_nhds_top_iff_natCast_lt.mpr fun k =>
    Filter.eventually_atTop.mpr ⟨k, fun n hn => ?_⟩
  rw [PowerSeries.order_X_pow]
  norm_cast
  omega
end QEC.Coding.TannerLiftedProduct
end

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Filter PowerSeries
open scoped PowerSeries.WithPiTopology Topology
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution :
    Multipliable (fun n : ℕ =>
      (1 : ℚ⟦X⟧) + PowerSeries.X ^ (2 * (n + 1))) :=
  PowerSeries.WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top ℚ
    tendsto_order_X_pow_two_mul_succ
end QEC.Coding.TannerLiftedProduct
