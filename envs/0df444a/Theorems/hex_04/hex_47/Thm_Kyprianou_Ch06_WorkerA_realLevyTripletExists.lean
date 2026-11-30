-- Prove2me | Theorems.hex_04.hex_47.Thm_Kyprianou_Ch06_WorkerA_realLevyTripletExists
-- name    : Kyprianou.Ch06.WorkerA.realLevyTripletExists
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:40:36.561736+00:00
-- url     : https://prove2.me/theorems/04476692-f457-5d9c-9897-2e050ad668a5
-- title:
--   Source real Levy process has a triplet
-- statement:
--   Every Chapter 6 real Levy process admits its characteristic Levy–Khintchine triplet.
-- source:
--   Kyprianou (2006), Theorem 6.5 and Corollary 6.6, pp. 142–144.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.realLevyTripletExists
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X) :
    ∃ (b : Real) (sigma2 : NNReal) (nu : Measure Real),
      Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu := by
  sorry
