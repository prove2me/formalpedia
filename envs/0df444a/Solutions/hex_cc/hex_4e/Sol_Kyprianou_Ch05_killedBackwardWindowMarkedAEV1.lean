-- Prove2me | solution 1 for Kyprianou.Ch05.killedBackwardWindowMarkedAEV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T17:14:03.442613+00:00
-- url     : https://prove2.me/submissions/c8708e55-f794-4a16-b185-290e44090c26

import Theorems.hex_69.hex_09.Thm_Kyprianou_Ch05_jointMonotonePassageClockBorelV1
import Theorems.hex_01.hex_2c.Thm_Kyprianou_Ch05_killedSubordinatorStrictMonoInfiniteActivityV1
import Theorems.hex_ec.hex_1f.Thm_Kyprianou_Ch05_strictKilledClockFromUnkilledV1
import Theorems.hex_e9.hex_7e.Thm_Kyprianou_Ch05_strictPassageWindowEquivV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- On the conull strictly increasing cadlag paths, visits to a half-open spatial window are equivalent to a finite killed passage at the lower endpoint with post-value below the upper endpoint. -/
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
    (r x : ℝ) (hr : 0 < r) :
    {w | ∃ s : NNReal, (s : WithTop NNReal) < death w ∧ r ≤ Y s w ∧ Y s w < x} =ᵐ[P]
      {w | PassageFinite Y death r w ∧ Y (passageFiniteTime Y death r w) w < x} := by
  obtain ⟨T,_,hT⟩ := jointMonotonePassageClockBorelV1
  have hm := killedSubordinatorStrictMonoInfiniteActivityV1 P Y death eta d Pi Phi
    hKilled hTriplet hLaplaceLaw hInfinite
  filter_upwards [hm,hKilled.1.1.cadlag_ae] with w hw hc
  let f : NNReal → ℝ := fun t => Y t w
  have hz : f 0 = 0 := congrFun hKilled.1.1.start_zero w
  have hTr := hT r f hr hw.monotone hz
  have hclock := strictKilledClockFromUnkilledV1 Y death r w (T (r,f)) hTr
  apply propext
  refine (strictPassageWindowEquivV1 f hw hz (fun t => (hc t).1)
    r x (by exact hr) (T (r,f)) (death w : ENNReal) hTr).trans ?_
  by_cases hd : T (r,f) < (death w : ENNReal)
  · rw [if_pos hd] at hclock
    have hf : PassageFinite Y death r w := by
      intro htop
      rw [htop] at hclock
      exact (ne_of_lt (hd.trans_le le_top)) hclock.symm
    have ht : passageFiniteTime Y death r w = (T (r,f)).toNNReal :=
      congrArg ENNReal.toNNReal hclock
    change (_ ∧ Y (T (r,f)).toNNReal w < x) ↔ (_ ∧ Y (passageFiniteTime Y death r w) w < x)
    rw [ht]
    simp [hd,hf]
  · rw [if_neg hd] at hclock
    exact ⟨fun h => False.elim (hd h.1),fun h => False.elim (h.1 hclock)⟩
