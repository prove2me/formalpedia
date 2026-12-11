-- Prove2me | solution 1 for WindTurbineReversalV2.convex_order_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T20:08:53.909956+00:00
-- url     : https://prove2.me/submissions/bb12c208-e031-405b-94f3-6048341adadb

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY
import Theorems.hex_4f.hex_d8.Thm_WindTurbineReversalV2_hinge_expectation_recovery
import Theorems.hex_93.hex_86.Thm_WindTurbineReversalV2_wSum_mono

open WindTurbineReversalV2

theorem solution (w1 v1 w2 v2 knots jumps : Nat → Int) (d0 s0 : Int) (n1 n2 m : Nat)
    (hW : totW w1 n1 = totW w2 n2)
    (hM : wSum w1 v1 n1 = wSum w2 v2 n2)
    (hconv : ∀ j, j < m → 0 ≤ jumps j)
    (hcx : ∀ j, j < m → wSum w1 (fun i => ipos (v1 i - knots j)) n1 ≤
                        wSum w2 (fun i => ipos (v2 i - knots j)) n2) :
    wSum w1 (fun i => hingeEval d0 s0 knots jumps m (v1 i)) n1 ≤
    wSum w2 (fun i => hingeEval d0 s0 knots jumps m (v2 i)) n2 := by
  rw [hinge_expectation_recovery, hinge_expectation_recovery, hW, hM]
  have hsum := wSum_mono jumps
    (fun j => wSum w1 (fun i => ipos (v1 i - knots j)) n1)
    (fun j => wSum w2 (fun i => ipos (v2 i - knots j)) n2) m hconv hcx
  omega
