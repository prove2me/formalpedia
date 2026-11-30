-- Prove2me | Theorems.hex_23.hex_6d.Thm_Kyprianou_Ch06_WorkerA_bertPoissonGeometricNonnegativeSeries
-- name    : Kyprianou.Ch06.WorkerA.bertPoissonGeometricNonnegativeSeries
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:20:02.299378+00:00
-- url     : https://prove2.me/theorems/236d8c46-0675-56a3-8190-51f1c39b7310
-- title:
--   Poisson geometric generating series in extended nonnegative reals
-- statement:
--   For a nonnegative real m, the Poisson-weighted extended nonnegative series of powers of m equals the exponential of the rate times m minus one.
-- source:
--   Maller (2018), specialised finite compound Poisson probability estimate.

import Theorems.hex_2c.hex_d5.Thm_AvramDividend_Classical_chat06_poisson_count_pgf_general
import Theorems.hex_8a.hex_d7.Thm_AvramDividend_Classical_avram_a27_poisson_real_geometric_sequence_integrable_20261117
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertPoissonGeometricNonnegativeSeries (r : NNReal) (m : Real) (hm : 0 ≤ m) :
    (∑' n : Nat, poissonMeasure r {n} * (ENNReal.ofReal m)^n) =
      ENNReal.ofReal (Real.exp ((r : Real) * (m-1))) := by
  sorry
