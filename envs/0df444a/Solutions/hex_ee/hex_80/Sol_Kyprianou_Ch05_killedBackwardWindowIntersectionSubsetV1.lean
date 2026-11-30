-- Prove2me | solution 1 for Kyprianou.Ch05.killedBackwardWindowIntersectionSubsetV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:47:35.7613+00:00
-- url     : https://prove2.me/submissions/24934a88-ff0a-41e5-b12d-88b3c980426b

import Theorems.hex_69.hex_09.Thm_Kyprianou_Ch05_jointMonotonePassageClockBorelV1
import Theorems.hex_e3.hex_34.Thm_Kyprianou_Ch05_unkilledClockFiniteInfiniteActivityV1
import Theorems.hex_5e.hex_4a.Thm_Kyprianou_Ch05_killedPathClockFiniteTieNullV1
import Theorems.hex_d9.hex_67.Thm_Kyprianou_Ch05_noDepartureByJumpInfiniteActivityV1
import Theorems.hex_01.hex_2c.Thm_Kyprianou_Ch05_killedSubordinatorStrictMonoInfiniteActivityV1
import Theorems.hex_d5.hex_a4.Thm_Kyprianou_Ch05_strictPassageBackwardWindowLimitV1
import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Theorems.hex_b1.hex_8f.Thm_Kyprianou_Ch05_monotoneStrictPassageBoundaryV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- Finite underlying passage and the absence of a death-clock tie yield a surviving clock with left limit x. The verified zero-undershoot no-departure theorem excludes overshooting x by a jump. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y Yleft : NNReal → Omega → Real)
    (death : Omega → WithTop NNReal)
    (eta d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (hKilled : IsKilledSubordinator P Y death eta)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ omega, Real.exp (-theta * Y t omega) ∂P) =
        Real.exp (-(t : Real) * (Phi theta - eta)))
    (hLeft : IsLeftLimitVersion P Y Yleft)
    (hInfinite : Pi (Set.Ioi (0 : Real)) = ⊤)
    (x : ℝ) (hx : 0 < x) :
    ∀ᵐ w ∂P,
      (∀ r : ℝ, 0 < r → r < x →
        ∃ s : NNReal, (s : WithTop NNReal) < death w ∧ r ≤ Y s w ∧ Y s w < x) →
      PassageFinite Y death x w ∧ passageOvershoot Y death x w = 0 := by
  obtain ⟨T,hTm,hT⟩ := jointMonotonePassageClockBorelV1
  have hfin := unkilledClockFiniteInfiniteActivityV1 P Y Yleft death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hLeft hInfinite x hx T hT
  have hTmx : Measurable (fun f : NNReal → ℝ => T (x,f)) :=
    hTm.comp (measurable_const.prodMk measurable_id)
  have htie : ∀ᵐ w ∂P, ¬ (T (x,fun t => Y t w) ≠ ⊤ ∧
      T (x,fun t => Y t w) = (death w : ENNReal)) :=
    ae_iff.mpr (by
      simpa only [not_not] using killedPathClockFiniteTieNullV1 P Y death eta hKilled
        (fun f => T (x,f)) hTmx)
  have hn : ∀ᵐ w ∂P, ¬ (PassageFinite Y death x w ∧
      0 < passageOvershoot Y death x w ∧ passageUndershoot Y Yleft death x w = 0) :=
    ae_iff.mpr (by
      simpa only [not_not] using (noDepartureByJumpInfiniteActivityV1
        P Y Yleft death eta d Pi Phi hKilled hTriplet hLaplaceLaw hLeft hInfinite x hx))
  have hm := killedSubordinatorStrictMonoInfiniteActivityV1 P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hInfinite
  filter_upwards [hfin,htie,hn,hm,hKilled.1.1.cadlag_ae,hLeft] with w hfw htw hnw hmw hcw hlw
  intro hw
  let f : NNReal → ℝ := fun t => Y t w
  let u := T (x,f)
  have hz : f 0 = 0 := congrFun hKilled.1.1.start_zero w
  have hTu := hT x f hx hmw.monotone hz
  obtain ⟨hd,hll⟩ := strictPassageBackwardWindowLimitV1 f hmw hz (fun t => (hcw t).1)
    x hx u (death w : ENNReal) hTu hfw (fun h => htw ⟨hfw,h⟩) hw
  have hclock := strictKilledClockFromUnkilledV1 Y death x w u hTu
  rw [if_pos hd] at hclock
  have hf : PassageFinite Y death x w := by
    intro htop
    rw [htop] at hclock
    exact hfw hclock.symm
  have ht : passageFiniteTime Y death x w = u.toNNReal := congrArg ENNReal.toNNReal hclock
  have hb := monotoneStrictPassageBoundaryV1 f hmw.monotone hz (fun t => (hcw t).1)
    x hx u hTu hfw
  letI : (nhdsWithin u.toNNReal (Iio u.toNNReal)).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨0,hb.1⟩
  have hleft : Yleft u.toNNReal w = Function.leftLim f u.toNNReal :=
    tendsto_nhds_unique (hlw _ hb.1) (hmw.monotone.tendsto_leftLim _)
  have hunder : passageUndershoot Y Yleft death x w = 0 := by
    unfold passageUndershoot
    rw [ht,hleft,hll,sub_self]
  refine ⟨hf,?_⟩
  by_contra hne
  have hnonneg : 0 ≤ passageOvershoot Y death x w := by
    unfold passageOvershoot
    rw [ht]
    exact sub_nonneg.mpr hb.2.1
  exact hnw ⟨hf,lt_of_le_of_ne hnonneg (Ne.symm hne),hunder⟩
