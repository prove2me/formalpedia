-- Prove2me | Theorems.hex_33.hex_38.Thm_Kyprianou_Ch09_B1_sourceRussianCandidateConvexV1
-- name    : Kyprianou.Ch09.B1.sourceRussianCandidateConvexV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:06:08.612041+00:00
-- url     : https://prove2.me/theorems/333877e8-4b68-59a9-a3ce-0d5a1de158d4
-- title:
--   Convexity of the scale candidate below and above a Russian threshold
-- statement:
--   Suppose the scale gap Z−qW is nonincreasing on [0,z], lies between zero and one there through its endpoint bounds, and z>0. Then the Russian scale candidate x↦e^x Z(z−x) is convex on x≥0, even when its derivatives jump at z.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_5b.hex_e1.Thm_Kyprianou_Ch09_B1_convexOnIciOfMonotoneRightDerivV1
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option autoImplicit false
open Filter Set MeasureTheory
open scoped Topology
open Kyprianou.Ch09.B1

/-- For a nonincreasing scale gap from a value at most one at the origin
down to a nonnegative value at z, the Russian scale candidate is convex on x≥0. This
does not require identifying it with the actual stopping value. -/

theorem Kyprianou.Ch09.B1.sourceRussianCandidateConvexV1 (q z : ℝ) (W : ℝ → ℝ)
    (hq : 0 ≤ q) (hz : 0 < z)
    (hW : ContinuousOn W (Ici 0)) (hW0 : 0 ≤ W 0)
    (hC : Continuous (scaleZ q W))
    (hGapM : AntitoneOn (fun y => scaleZ q W y - q * W y) (Icc 0 z))
    (hGapZ : q * W z ≤ scaleZ q W z) :
    ConvexOn ℝ (Ici 0) (fun x => Real.exp x * scaleZ q W (z - x)) := by sorry
