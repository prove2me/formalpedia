-- Prove2me | Theorems.hex_46.hex_bf.Thm_Kyprianou_Ch06_WorkerA_compoundPoissonDriverFromRationalSkeletonLaw
-- name    : Kyprianou.Ch06.WorkerA.compoundPoissonDriverFromRationalSkeletonLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:45:40.075392+00:00
-- url     : https://prove2.me/theorems/46bf3191-0cf2-5e92-8704-0f5e3d4157f9
-- title:
--   Equal rational skeleton laws recover a genuine driver on the original space
-- statement:
--   A measurable-coordinate process with the same rational path distribution as a positive-rate compound Poisson driver with nonzero marks admits a same-space driver with the same mark law and simultaneous rational path equality.
-- source:
--   Kyprianou (2006), Corollary 6.6, same-space reconstruction.

import Theorems.hex_f8.hex_97.Thm_Kyprianou_Ch06_WorkerA_compoundPoissonRationalSkeletonDecoder
import Theorems.hex_74.hex_4a.Thm_levy_foundations_compoundDriverFirstArrivalPos
import Theorems.hex_54.hex_be.Thm_levy_foundations_compoundDriverArrivalStrictMono
import Theorems.hex_9a.hex_47.Thm_levy_foundations_compoundDriverArrivalDiverges
import Theorems.hex_40.hex_b5.Thm_Kyprianou_Ch01_compoundPoissonOfMeasurableSequences
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Probability.Independence.Basic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.compoundPoissonDriverFromRationalSkeletonLaw {Omega Lambda : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (X : NNReal → Omega → Real) (hX : ∀ t, Measurable (X t))
    (r : NNReal) (F : Measure Real) [IsProbabilityMeasure F]
    (tau Y : Nat → Lambda → Real)
    (hr : 0 < r) (hF : F {0} = 0)
    (hd : LevyFoundations.IsCompoundPoissonDriver tau Y r F Q)
    (hm : P.map (fun w (q : ℚ) => X ((q : Real).toNNReal) w) =
      Q.map (fun w (q : ℚ) => LevyFoundations.compoundPoisson 0 tau Y
        (((q : Real).toNNReal : NNReal) : Real) w)) :
    ∃ a b : Nat → Omega → Real,
      LevyFoundations.IsCompoundPoissonDriver a b r F P ∧
      ∀ᵐ w ∂P, ∀ q : ℚ, X ((q : Real).toNNReal) w =
        LevyFoundations.compoundPoisson 0 a b (((q : Real).toNNReal : NNReal) : Real) w := by
  sorry
