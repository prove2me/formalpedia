-- Prove2me | Theorems.hex_1a.hex_3e.Thm_Kyprianou_Ch06_WorkerC1_meshPotentialBaseProperties
-- name    : Kyprianou.Ch06.WorkerC1.meshPotentialBaseProperties
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T22:10:03.288848+00:00
-- url     : https://prove2.me/theorems/1a3ef108-0837-5837-9c97-add7d4d8b676
-- title:
--   Mesh potential first moment and measurability
-- statement:
--   For the delayed maximum-contact mesh, the normalised discounted potential is integrable with integrable square and has expectation one; each finite-horizon cumulative discounted potential is measurable at that horizon and integrable.
-- source:
--   Raw mesh restart, geometric discounted domination, and the renewal first-moment identity.

import Mathlib
import Theorems.hex_a0.hex_4d.Thm_Kyprianou_Ch06_WorkerC1_commonRawGreedyMeshRestart
import Theorems.hex_89.hex_e8.Thm_Kyprianou_Ch06_WorkerC1_greedyMeshUnitMeanPotential
import Theorems.hex_fb.hex_16.Thm_Kyprianou_Ch06_WorkerC1_discountedMeshMeasurableIntegrable
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC1.meshPotentialBaseProperties
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hF : IsFiltration F ∧ IsRightContinuousFiltration F)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hIndependentOfPast : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real)
      (B : Set Omega), (∀ i, MeasurableSet (A i)) →
      @MeasurableSet Omega (F s) B →
      P {omega | omega ∈ B ∧ ∀ i : Fin k,
        X (s + times i) omega - X s omega ∈ A i} =
      P B * P {omega | ∀ i : Fin k, X (times i) omega ∈ A i})
    (d c : Nat → NNReal) (hd : ∀ n, 0 < d n)
    (hc : ∀ n, 0 < c n) (hclim : Tendsto c atTop (nhds 0))
    (T : Nat → Nat → Omega → WithTop NNReal)
    (hT0 : ∀ n w, T n 0 w = 0)
    (hRec : ∀ n i w, T n (i+1) w =
      sInf ((fun r : NNReal => (r : WithTop NNReal)) '' 
        {r | T n i w + (d n : WithTop NNReal) < (r : WithTop NNReal) ∧
          r ∈ MaximumContactTimes X w}))
    (hStop : ∀ n i, IsStopTime F (T n i))
    (hNorm : ∀ n, c n = (1 - ∫ w, (if T n 1 w = ⊤ then 0 else
      Real.exp (-(((T n 1 w).untopD 0 : NNReal) : Real))) ∂P).toNNReal) :
    let D (n i : Nat) (w : Omega) : Real :=
      if T n i w = ⊤ then 0 else Real.exp (-(((T n i w).untopD 0 : NNReal) : Real))
    let V (n : Nat) (w : Omega) : Real := (c n : Real) * ∑' i, D n i w
    let Z (n : Nat) (t : NNReal) (w : Omega) : Real :=
      (c n : Real) * ∑' i, if T n i w ≤ (t : WithTop NNReal) then D n i w else 0
    (∀ n, Integrable (V n) P ∧ Integrable (fun w => (V n w)^2) P ∧
      (∫ w, V n w ∂P) = 1) ∧
    (∀ n t, Measurable[F t] (Z n t) ∧ Integrable (Z n t) P) := by
  sorry
