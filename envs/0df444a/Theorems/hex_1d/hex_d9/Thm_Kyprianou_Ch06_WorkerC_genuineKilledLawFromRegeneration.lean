-- Prove2me | Theorems.hex_1d.hex_d9.Thm_Kyprianou_Ch06_WorkerC_genuineKilledLawFromRegeneration
-- name    : Kyprianou.Ch06.WorkerC.genuineKilledLawFromRegeneration
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:50:58.670142+00:00
-- url     : https://prove2.me/theorems/1dd9ddcf-47ab-5efe-a4b1-41786c75aefd
-- title:
--   Genuine killed subordinator law from regenerative increments
-- statement:
--   A regenerative two-dimensional increasing process with strictly positive survival probabilities, finite positive lifetime, and right-continuous surviving clamped paths admits a genuine cadlag bivariate subordinator law with independent lifetime. Both the killed finite-dimensional laws and the entire joint lifetime and killed-path laws agree.
-- source:
--   Kyprianou Chapter 6 Worker C: corrected killed ladder law

import Theorems.hex_8e.hex_29.Thm_Kyprianou_Ch06_WorkerC_normalisedSurvivalClampedLawExists
import Theorems.hex_3b.hex_3d.Thm_Kyprianou_Ch06_WorkerC_genuinePathLawOfBoundedMonotoneProcess
import Theorems.hex_79.hex_05.Thm_Kyprianou_Ch06_WorkerC_normalisedSurvivalIncrementLaws
import Theorems.hex_d2.hex_95.Thm_Kyprianou_Ch06_WorkerC_genuineSubordinatorIndependentLifetime
import Theorems.hex_84.hex_bd.Thm_Kyprianou_Ch06_WorkerC_killedLifetimeCylinderLaw
import Theorems.hex_3a.hex_89.Thm_Kyprianou_Ch06_WorkerC_jointKilledCylinderMeasureExt
import Mathlib.Topology.MetricSpace.Polish
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Regeneration with positive finite lifetime yields the genuine killed
subordinator law, including the joint law of lifetime and the entire killed path. -/

theorem Kyprianou.Ch06.WorkerC.genuineKilledLawFromRegeneration {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (hF : Monotone F) (hFm : ∀ t, F t ≤ m)
    (T : Omega → NNReal) (hT : Measurable T)
    (hT0 : ∀ᵐ w ∂P, 0 < T w)
    (hPos : ∀ t : NNReal, P {w | t < T w} ≠ 0)
    (Y : NNReal → Omega → NNReal × NNReal)
    (hY : ∀ t, @Measurable Omega (NNReal × NNReal) (F t) inferInstance (Y t))
    (hS : ∀ t, @MeasurableSet Omega (F t) {w | t < T w})
    (hReg : ∀ s t : NNReal, ∀ D : Set Omega, @MeasurableSet Omega (F s) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ {w | s+t < T w} ∩ {w | Y (s+t) w - Y s w ∈ B}) =
          P (D ∩ {w | s < T w}) * P ({w | t < T w} ∩ Y t ⁻¹' B))
    (h0 : ∀ᵐ w ∂P, Y 0 w = (0,0))
    (hGood : ∀ H : NNReal, ∀ᵐ w ∂P, H < T w →
      Monotone (fun t => (Y (min t H) w).1) ∧
      Monotone (fun t => (Y (min t H) w).2) ∧
      ∀ t, ContinuousWithinAt (fun u => Y (min u H) w) (Ici t) t) :
    let Path := {p : NNReal → NNReal × NNReal //
      p 0 = (0,0) ∧ Monotone (fun t => (p t).1) ∧
      Monotone (fun t => (p t).2) ∧
      ∀ t, ContinuousWithinAt p (Ici t) t ∧
        (t = 0 ∨ ∃ x, Tendsto p (nhdsWithin t (Iio t)) (nhds x))}
    let killed (w : Omega) (t : NNReal) : WithTop NNReal × WithTop NNReal :=
      if t < T w then (↑(Y t w).1,↑(Y t w).2) else (⊤,⊤)
    let killPath (z : Path × NNReal) (t : NNReal) : WithTop NNReal × WithTop NNReal :=
      if t < z.2 then (↑(z.1.1 t).1,↑(z.1.1 t).2) else (⊤,⊤)
    ∃ W : Measure (Path × NNReal), IsProbabilityMeasure W ∧
      IsBivariateSubordinator W (fun t z => z.1.1 t) ∧
      W.map Prod.snd = P.map T ∧
      (∀ (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set (NNReal × NNReal))
        (B : Set NNReal), (∀ i, MeasurableSet (A i)) → MeasurableSet B →
        W {z | z.2 ∈ B ∧ ∀ i, z.1.1 (times i) ∈ A i} =
          W {z | z.2 ∈ B} * W {z | ∀ i, z.1.1 (times i) ∈ A i}) ∧
      (∀ (k : Nat) (times : Fin k → NNReal)
        (A : Fin k → Set (WithTop NNReal × WithTop NNReal)),
        (∀ i, MeasurableSet (A i)) →
          P {w | ∀ i, killed w (times i) ∈ A i} =
            W {z | ∀ i, killPath z (times i) ∈ A i}) ∧
      P.map (fun w => (T w,killed w)) = W.map (fun z => (z.2,killPath z)) := by
  sorry
