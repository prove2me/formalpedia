-- Prove2me | Theorems.hex_20.hex_78.Thm_genuineBivariatePathLawMatchesItsCanonicalPositivePoissonModelV1
-- name    : genuineBivariatePathLawMatchesItsCanonicalPositivePoissonModelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T00:00:57.422148+00:00
-- url     : https://prove2.me/theorems/20780b00-d14c-5c8f-b09b-fe7b192ebba1
-- title:
--   A genuine bivariate subordinator matches its canonical positive Poisson model on whole paths
-- statement:
--   The common Poisson point family carrying the genuine bivariate intensity reconstructs an equal-law real pair. Both coordinates are measurable, nondecreasing, right-continuous and start at zero. Every positive-time marked atom is the corresponding joint jump, and all positive height jumps arise this way.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Theorems.hex_e9.hex_f4.Thm_Kyprianou_Ch05_canonicalBivariatePoissonProjectionLinearV1
import Theorems.hex_bc.hex_ac.Thm_Kyprianou_Ch05_canonicalPositivePoissonStationaryIncrementsV1WeightedV1
import Theorems.hex_6f.hex_94.Thm_Kyprianou_Ch05_pairStationaryOfProjectionStationarityV1
import Theorems.hex_46.hex_a6.Thm_Kyprianou_Ch05_bivariateTruncatedProjectionIntegrableV1
import Theorems.hex_02.hex_59.Thm_Kyprianou_Ch05_positivePoissonStripMeasurableAmbientV1WeightedV1
import Theorems.hex_be.hex_21.Thm_Kyprianou_Ch05_canonicalPositivePoissonCadlagMonotoneV1WeightedV1
import Mathlib.MeasureTheory.Measure.Map
import Theorems.hex_7b.hex_75.Thm_Kyprianou_Ch05_canonicalBivariatePoissonMarginalsV1
import Theorems.hex_8c.hex_37.Thm_Kyprianou_Ch05_bivariateWholePathAEMeasurableV1
import Theorems.hex_54.hex_da.Thm_Kyprianou_Ch05_canonicalBivariatePoissonMarkJumpV1
import Theorems.hex_32.hex_38.Thm_Kyprianou_Ch05_pairWholePathLawEqOfMarginalsV1
import Theorems.hex_d7.hex_8b.Thm_Kyprianou_Ch05_commonPoissonPairIndependentIncrementsV1
import Theorems.hex_b6.hex_12.Thm_Kyprianou_Ch02_levyCoordinateAEMeasurableV1
import Definitions.hex_de.hex_e2.Def_Kyprianou_Ch05_BivariateKilledSubordinator
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
open Set Filter MeasureTheory ProbabilityTheory Topology Complex Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
open Set Topology Kyprianou.Ch05
open scoped Classical
open Complex

theorem genuineBivariatePathLawMatchesItsCanonicalPositivePoissonModelV1
    {Omega Lambda : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (eta dX dY : Real) (Pi : Measure (Real × Real)) [SigmaFinite Pi]
    (hBivariate : IsKilledBivariateSubordinator P X Y death eta dX dY Pi)
    (hJointStationary : ∀ s t : NNReal,
      P.map (fun omega : Omega =>
        (X (s+t) omega - X s omega, Y (s+t) omega - Y s omega)) =
      P.map (fun omega : Omega => (X t omega, Y t omega)))
    (hJointIndependent : ∀ (n : Nat) (times : Fin (n+1) → NNReal),
      Monotone times →
      iIndepFun (fun i : Fin n => fun omega : Omega =>
        (X (times i.succ) omega - X (times i.castSucc) omega,
         Y (times i.succ) omega - Y (times i.castSucc) omega)) P)
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (K : ℕ → Lambda → ℕ) (Z : ℕ → ℕ → Lambda → ℝ × (ℝ × ℝ))
    (hd : IsPoissonPointFamily K Z ((volume : Measure ℝ).prod Pi) Q) :
    let C := fun (q : ℝ × ℝ → ℝ) (c : ℝ) (t : NNReal) (w : Lambda) =>
      c*(t : ℝ) + (∫⁻ z in Ioc (0 : ℝ) (t : ℝ) ×ˢ {y | 0 < q y},
        ENNReal.ofReal (q z.2) ∂(poissonRandomMeasure K Z w)).toReal
    let CX := C Prod.fst dX
    let CY := C Prod.snd dY
    (∀ t, Measurable (CX t) ∧ Measurable (CY t)) ∧
      P.map (fun w t => (X t w,Y t w)) = Q.map (fun w t => (CX t w,CY t w)) ∧
      (∀ w, CX 0 w = 0 ∧ CY 0 w = 0) ∧
      (∀ᵐ w ∂Q, Monotone (fun t => CX t w) ∧ Monotone (fun t => CY t w) ∧
        ∀ t, ContinuousWithinAt (fun u => CX u w) (Ici t) t ∧
             ContinuousWithinAt (fun u => CY u w) (Ici t) t) ∧
      (∀ᵐ w ∂Q,
        (∀ i : ℕ × ℕ, i.2 < K i.1 w → 0 < (Z i.1 i.2 w).1 →
          let s := (Z i.1 i.2 w).1.toNNReal
          (CX s w-Function.leftLim (fun t => CX t w) s,
            CY s w-Function.leftLim (fun t => CY t w) s) = (Z i.1 i.2 w).2) ∧
        (∀ s : NNReal, 0 < s → 0 < CY s w-Function.leftLim (fun t => CY t w) s →
          ∃ i : ℕ × ℕ, i.2 < K i.1 w ∧ (Z i.1 i.2 w).1 = (s:ℝ))) := by sorry
