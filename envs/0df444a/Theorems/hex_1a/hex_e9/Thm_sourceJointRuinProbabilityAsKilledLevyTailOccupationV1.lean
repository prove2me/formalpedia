-- Prove2me | Theorems.hex_1a.hex_e9.Thm_sourceJointRuinProbabilityAsKilledLevyTailOccupationV1
-- name    : sourceJointRuinProbabilityAsKilledLevyTailOccupationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T17:09:24.884857+00:00
-- url     : https://prove2.me/theorems/1ae9f491-0c5f-5b0f-b127-dcb8cd388ad9
-- title:
--   A positive joint ruin rectangle as the killed-path jump-tail integral
-- statement:
--   For any real Lévy process with its left-limit version and jump triplet, integrate the Lévy tail along the path before strict passage to obtain the event of an overshoot above a and pre-ruin deficit above z. Countably many discontinuities and the passage instant contribute no occupation time.
-- source:
--   Kyprianou (2006), Chapter 7, supporting lemma for the exact heavy-tail ruin rectangle in Theorem 7.16(ii).

import Mathlib
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_0a.hex_77.Thm_strictUpcrossingPositiveOvershootSelectsUniqueTimeV1
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Mathlib.Tactic.Linarith
import Theorems.hex_57.hex_92.Thm_quintupleJumpLawAsPrePassageOccupationV1
import Theorems.hex_4b.hex_76.Thm_Kyprianou_Ch02_cadlagNNRealDiscontinuitiesCountableV1
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_62.hex_b2.Thm_Kyprianou_Ch06_strictUpperEntranceAEMeasurable
open MeasureTheory Set Filter Kyprianou.Ch08
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open MeasureTheory Set Filter Kyprianou.Ch07
open scoped ENNReal NNReal
open Kyprianou.Ch06 Kyprianou.Ch07 Classical
open scoped Topology

theorem sourceJointRuinProbabilityAsKilledLevyTailOccupationV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Xleft : NNReal → Ω → ℝ) (b : ℝ) (s : NNReal) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b s Pi)
    (hL : Kyprianou.Ch05.IsLeftLimitVersion P X Xleft)
    (x a z : ℝ) (hx : 0 < x) (ha : 0 < a) (hz : 0 < z) :
    P {w | Kyprianou.Ch05.PassageFinite X (fun _ => ⊤) x w ∧
          a < Kyprianou.Ch05.passageOvershoot X (fun _ => ⊤) x w ∧
          z < -Xleft (Kyprianou.Ch05.passageFiniteTime X (fun _ => ⊤) x w) w} =
    (∫⁻ w, ∫⁻ u : ℝ in Ioi 0,
      if ((Real.toNNReal u : NNReal) : WithTop NNReal) < firstEntranceTime X 0 (Ioi x) w ∧
          x+z < x-X u.toNNReal w then Pi (Ioi (x-X u.toNNReal w+a)) else 0 ∂volume ∂P) := by sorry
