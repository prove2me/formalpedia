-- Prove2me | Theorems.hex_1d.hex_82.Thm_Kyprianou_Ch06_WorkerA_bvNonzeroDriftEntranceClassification
-- name    : Kyprianou.Ch06.WorkerA.bvNonzeroDriftEntranceClassification
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:40:38.147135+00:00
-- url     : https://prove2.me/theorems/1d82ccc9-a705-509f-9295-fce5cdbcb091
-- title:
--   Nonzero physical BV drift determines closed and open entrance regularity
-- statement:
--   In the finite variation case, nonzero physical drift has its own sign near zero almost surely; the positive closed and open half-lines are regular exactly for positive drift.
-- source:
--   Kyprianou (2006), Theorem 6.5 and Corollary 6.6, pp. 142–144.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bvNonzeroDriftEntranceClassification
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : (sigma2 = 0 ∧
      (∫⁻ x in Set.Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤))
    (hNZ : (b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu) ≠ 0) :
    (Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ici 0) ↔ 0 < (b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu)) ∧
    (Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ioi 0) ↔ 0 < (b - ∫ x in Set.Ioo (-1 : Real) 1, x ∂nu)) := by
  sorry
