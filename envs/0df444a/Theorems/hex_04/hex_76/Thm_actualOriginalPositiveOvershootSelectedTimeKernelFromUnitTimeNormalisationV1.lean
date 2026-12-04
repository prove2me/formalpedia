-- Prove2me | Theorems.hex_04.hex_76.Thm_actualOriginalPositiveOvershootSelectedTimeKernelFromUnitTimeNormalisationV1
-- name    : actualOriginalPositiveOvershootSelectedTimeKernelFromUnitTimeNormalisationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T20:45:13.939155+00:00
-- url     : https://prove2.me/theorems/04767768-3959-592b-8564-895553bec296
-- title:
--   Original selected-time positive overshoot kernel from the actual normalized ladder potentials
-- statement:
--   For a non-compound Lévy process with actual up/down clocks normalized by the product of their unit-time logarithms, the joint positive overshoot, age, and last-maximum time on any selected chronological bands have the original quintuple-law marginal, using the actual ascending and descending ladder renewal potentials.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Theorems.hex_a3.hex_9a.Thm_realLevyTripletAndLeftVersionPreservedByCompletionV1
import Theorems.hex_47.hex_6c.Thm_tendsto_leftLimWithin_of_tendsto
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Theorems.hex_92.hex_3e.Thm_actualBivariateLadderPotentialExistsOnCompleteSampleV1
import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
import Mathlib
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_93.hex_c1.Thm_Kyprianou_Ch06_wienerHopfFactorisationAllFourPartsV2
import Theorems.hex_ae.hex_a4.Thm_Kyprianou_Ch07_quintupleFirstPassageLaw
import Theorems.hex_b6.hex_2c.Thm_Kyprianou_Ch07_realLevyProcessNegation
import Theorems.hex_0a.hex_4e.Thm_actualAdmissibleInverseLadderBivariateExponentOnAnySpaceV1
import Theorems.hex_8e.hex_b1.Thm_noncompoundExponentialClockExtensionPreservesLevyAndLocalTimesV1
import Theorems.hex_0a.hex_77.Thm_strictUpcrossingPositiveOvershootSelectsUniqueTimeV1
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06 Kyprianou.Ch07 Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem actualOriginalPositiveOvershootSelectedTimeKernelFromUnitTimeNormalisationV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (F : NNReal → MeasurableSpace Ω)
    (Lup Ldown : NNReal → Ω → NNReal)
    (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ) (Uhat : Measure (NNReal × ℝ))
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hTriplet : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hUp : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hDown : IsAdmissibleLocalTimeAtMaximum P F (fun t w => -X t w) Ldown)
    (hUhat : ∀ B : Set (NNReal × ℝ), MeasurableSet B →
      Uhat B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime Ldown s.toNNReal w
        t ≠ ⊤ ∧ ((t.untopD 0),runningMaximum (fun t w => -X t w) (t.untopD 0) w) ∈ B} ∂volume)
    (hScale : Real.log (∫ w, let t := inverseLocalTime Lup 1 w
      if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0 : NNReal):ℝ)) ∂P) *
      Real.log (∫ w, let t := inverseLocalTime Ldown 1 w
      if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0 : NNReal):ℝ)) ∂P) = 1) :
    ∃ U : Measure (NNReal × ℝ),
      (∀ B : Set (NNReal × ℝ), MeasurableSet B →
        U B = ∫⁻ s : ℝ in Ici 0, P {w | let t := inverseLocalTime Lup s.toNNReal w
          t ≠ ⊤ ∧ ((t.untopD 0),runningMaximum X (t.untopD 0) w) ∈ B} ∂volume) ∧
      ∀ (At As : Set NNReal), MeasurableSet At → MeasurableSet As →
        ∀ x y : ℝ, 0 < x → 0 < y →
        let V := (U.restrict (Prod.fst ⁻¹' As)).map Prod.snd
        let death : Ω → WithTop NNReal := fun _ => ⊤
        P {w | let t := Kyprianou.Ch05.passageFiniteTime X death x w
          Kyprianou.Ch05.PassageFinite X death x w ∧ y < X t w-x ∧
          (t-lastMaximumContactBeforeUpcrossing X x w) ∈ At ∧
          lastMaximumContactBeforeUpcrossing X x w ∈ As} =
        ∫⁻ g in Icc 0 x, ∫⁻ z : NNReal × ℝ in {z | z.1 ∈ At ∧ 0 ≤ z.2},
          Pi (Ioi (y+x-g+z.2)) ∂Uhat ∂V := by
  sorry
