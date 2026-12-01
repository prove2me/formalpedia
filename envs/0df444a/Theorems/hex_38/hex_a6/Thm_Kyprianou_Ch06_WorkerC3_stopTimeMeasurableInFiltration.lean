-- Prove2me | Theorems.hex_38.hex_a6.Thm_Kyprianou_Ch06_WorkerC3_stopTimeMeasurableInFiltration
-- name    : Kyprianou.Ch06.WorkerC3.stopTimeMeasurableInFiltration
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T08:21:22.484736+00:00
-- url     : https://prove2.me/theorems/38a62eb8-93af-50c9-9963-d51bd4675ab1
-- title:
--   A stopping time is a measurable extended-valued random variable
-- statement:
--   For a filtration whose events are measurable in the ambient measurable space, every extended nonnegative stopping time is measurable as a map into WithTop NNReal.
-- source:
--   Standard stopping-time measurability theorem.

import Theorems.hex_ad.hex_cf.Thm_Kyprianou_Ch06_WorkerC3_rawFiltrationRightEnvelope
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory
open scoped NNReal
open Kyprianou.Ch06
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.stopTimeMeasurableInFiltration {Omega : Type} [m : MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega) (hF : IsFiltration F)
    (T : Omega → WithTop NNReal) (hT : IsStopTime F T) :
    Measurable T := by
  sorry
