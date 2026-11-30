-- Prove2me | Theorems.hex_1f.hex_88.Thm_Kyprianou_Ch06_WorkerA_boundedVariationZeroDriftTripletFromScaledCharLimit
-- name    : Kyprianou.Ch06.WorkerA.boundedVariationZeroDriftTripletFromScaledCharLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:22:12.87888+00:00
-- url     : https://prove2.me/theorems/1f888ba7-ec6d-5c9c-85c4-3dbd6058f2b1
-- title:
--   Bounded-variation Lévy process with vanishing scaled small-time law has zero physical drift
-- statement:
--   Use the established triplet existence and bounded-variation necessity results for the actual process to obtain zero Gaussian variance and finite first small-jump moment. The previously verified path-slope argument identifies the almost-sure small-time slope as physical drift. The characteristic functions of the scaled marginals then converge to the characteristic function of a Dirac mass at that drift. The assumed limit one identifies the drift as zero. This shared result is directly applicable to both half-stable constructions.
-- source:
--   Kyprianou (2006), Exercise 6.1, with Chapter 2 variation criterion and Chapter 4 drift identification.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.boundedVariationZeroDriftTripletFromScaledCharLimit {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] (X : NNReal → Omega → Real)
    (hX : IsLevyProcess X P) (hm : ∀ t, Measurable (X t))
    (hPath : ∀ᵐ w ∂P, LocallyBoundedVariationOn (fun t => X t w) univ)
    (r : Nat → NNReal) (hr : Tendsto r atTop (𝓝[>] (0 : NNReal)))
    (hlim : ∀ xi : Real, Tendsto (fun n => charFun
      (P.map (fun w => X (r n) w / (r n : Real))) xi) atTop (𝓝 1)) :
    ∃ (b : Real) (sigma2 : NNReal) (nu : Measure Real),
      IsLevyKhintchineTriplet P X b sigma2 nu ∧ sigma2 = 0 ∧
      (∫⁻ x in Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤ ∧
      b - ∫ x in Ioo (-1 : Real) 1, x ∂nu = 0 := by
  sorry
