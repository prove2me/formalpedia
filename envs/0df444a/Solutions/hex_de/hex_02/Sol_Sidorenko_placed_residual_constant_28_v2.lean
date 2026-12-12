-- Prove2me | solution 1 for Sidorenko.placed_residual_constant_28_v2
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-12T16:33:01.879752+00:00
-- url     : https://prove2.me/submissions/fa434205-0fcd-4d39-98b4-4fa32c1e9e7a

import Definitions.hex_99.hex_89.Def_SidResidualBridgeCore2
set_option autoImplicit false
set_option maxHeartbeats 2000000

open Sidorenko in
theorem solution {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (basis : Pair → Option (V × V)) :
    -2 * (placedActiveCount basis : Int) +
        ((termsAfter K [] (placed basis)).map Term.residual).sum ≤
      28 * ((((stepsAfter K [] (placed basis)).map
        fun s => s.kind.singleBit).sum : Int) +
        2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)) := by
  let R : Int := -2 * (placedActiveCount basis : Int) +
    ((termsAfter K [] (placed basis)).map Term.residual).sum
  let d : Int := (((stepsAfter K [] (placed basis)).map
    fun s => s.kind.singleBit).sum : Int) +
    2 * ((searchOrder.map (placedBothCount (K := K) basis)).sum : Int)
  have h : 2 * R ≤ 56 * d := (placed_residual_constant (K := K) basis true).1
  change R ≤ 28 * d
  omega

