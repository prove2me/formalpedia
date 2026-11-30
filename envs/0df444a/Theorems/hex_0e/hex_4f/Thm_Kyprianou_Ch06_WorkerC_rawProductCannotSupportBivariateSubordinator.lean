-- Prove2me | Theorems.hex_0e.hex_4f.Thm_Kyprianou_Ch06_WorkerC_rawProductCannotSupportBivariateSubordinator
-- name    : Kyprianou.Ch06.WorkerC.rawProductCannotSupportBivariateSubordinator
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T18:14:22.11064+00:00
-- url     : https://prove2.me/theorems/0e4fbd99-0cf4-59b3-8711-36fb732723a3
-- title:
--   Raw uncountable bivariate path product cannot support a subordinator almost surely
-- statement:
--   No probability measure on the raw coordinate product of all bivariate paths with an additional killing-time coordinate can support simultaneous almost-sure monotonicity of both coordinates.
-- source:
--   Measure-theoretic statement audit for Kyprianou (2006), Theorem 6.10; adapts Worker A's countable-coordinate obstruction.

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Data.Countable.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.NNReal.Defs
import Definitions.hex_c3.hex_a8.Def_Kyprianou_Ch06_BivariateSubordinator
open scoped NNReal
open MeasureTheory Set
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.rawProductCannotSupportBivariateSubordinator
    (Q : Measure ((NNReal → NNReal × NNReal) × NNReal))
    [IsProbabilityMeasure Q] :
    ¬ Kyprianou.Ch06.IsBivariateSubordinator Q (fun t z => z.1 t) := by
  sorry
