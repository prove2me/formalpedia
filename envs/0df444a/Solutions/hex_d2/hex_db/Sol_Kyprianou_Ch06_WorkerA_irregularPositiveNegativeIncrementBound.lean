-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.irregularPositiveNegativeIncrementBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:50:37.15646+00:00
-- url     : https://prove2.me/submissions/95c9dc97-9fab-4d58-b288-14f41b122ffc

import Theorems.hex_e1.hex_a9.Thm_Kyprianou_Ch06_WorkerA_irregularPositiveGridContactBound
import Theorems.hex_d5.hex_e1.Thm_Kyprianou_Ch06_WorkerA_gridContactBoundImpliesNegativeIncrementBound
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open ProbabilityTheory Topology Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hirr : ¬ Kyprianou.Ch06.IsRegularFor P X 0 (Set.Ioi 0)) :
    ∃ (C : Real) (δ : NNReal), 0 ≤ C ∧ 0 < δ ∧
      ∀ t : NNReal, 0 < t → t < δ →
        (∫ w, min 1 (max 0 (-X t w)) ∂P) ≤ C * (t : Real) := by
  obtain ⟨T,R,p,hT,hR,hp,hc⟩ := Kyprianou.Ch06.WorkerA.irregularPositiveGridContactBound P X hX hirr
  exact Kyprianou.Ch06.WorkerA.gridContactBoundImpliesNegativeIncrementBound P X hX T R p hT hR hp hc
