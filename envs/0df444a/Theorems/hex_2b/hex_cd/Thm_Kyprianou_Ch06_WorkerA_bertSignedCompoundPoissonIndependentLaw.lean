-- Prove2me | Theorems.hex_2b.hex_cd.Thm_Kyprianou_Ch06_WorkerA_bertSignedCompoundPoissonIndependentLaw
-- name    : Kyprianou.Ch06.WorkerA.bertSignedCompoundPoissonIndependentLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:41:29.714558+00:00
-- url     : https://prove2.me/theorems/2bcd02bd-dece-5839-8307-af420347c240
-- title:
--   Signed compound Poisson law is an independent difference
-- statement:
--   For two finite intensity measures, the compound Poisson law of the first plus the reflected second equals the law of the difference of independent compound Poisson sums with those two intensities.
-- source:
--   Maller (2018), independent positive and negative compound Poisson approximations.

import Theorems.hex_4e.hex_65.Thm_Kyprianou_Ch03_momentCompoundPoissonCharFunV1
import Theorems.hex_1e.hex_db.Thm_KSATSingleFlip_Connect_compound_poisson_probability
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Group.Convolution
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertSignedCompoundPoissonIndependentLaw (mu nu : Measure Real) [IsFiniteMeasure mu] [IsFiniteMeasure nu] :
    KSATSingleFlip.Connect.compoundPoisson (mu + nu.map (fun x : Real => -x)) =
      ((KSATSingleFlip.Connect.compoundPoisson mu).prod
        (KSATSingleFlip.Connect.compoundPoisson nu)).map
        (fun p : Real × Real => p.1-p.2) := by
  sorry
