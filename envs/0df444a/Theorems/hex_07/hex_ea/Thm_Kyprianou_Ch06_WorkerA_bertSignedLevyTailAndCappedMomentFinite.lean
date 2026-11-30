-- Prove2me | Theorems.hex_07.hex_ea.Thm_Kyprianou_Ch06_WorkerA_bertSignedLevyTailAndCappedMomentFinite
-- name    : Kyprianou.Ch06.WorkerA.bertSignedLevyTailAndCappedMomentFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:36:15.054132+00:00
-- url     : https://prove2.me/theorems/07ea932a-dcd3-527c-b63d-d5ffba52b272
-- title:
--   Signed bounded variation Lévy tails and capped moments are finite
-- statement:
--   The positive and reflected negative restrictions of a bounded variation Lévy measure are positive-mark measures with finite tails away from zero and finite capped moments at every positive cap.
-- source:
--   Kyprianou (2006), Chapter 4 bounded variation Lévy measure integrability.

import Theorems.hex_d7.hex_c1.Thm_levy_foundations_finiteTail
import Theorems.hex_b1.hex_fe.Thm_ProbabilityTheory_IsLevyMeasure_isLevyMeasure_iff
import Theorems.hex_75.hex_31.Thm_Kyprianou_Ch05_bvMinAbsIntegrableV1
import Theorems.hex_d0.hex_1b.Thm_ProbabilityTheory_IsLevyMeasure_sigmaFinite
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertSignedLevyTailAndCappedMomentFinite (nu : Measure Real) (hnu : IsLevyMeasure nu)
    (hBV : (∫⁻ x in Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤) :
    let U := nu.restrict (Ioi (0 : Real))
    let V := (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)
    (∀ x > 0, U (Ici x) < ⊤ ∧ V (Ici x) < ⊤) ∧
    (∀ x > 0, (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂U) < ⊤ ∧
      (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u) ∂V) < ⊤) ∧
    (∀ᵐ x ∂U, 0 < x) ∧ (∀ᵐ x ∂V, 0 < x) := by
  sorry
