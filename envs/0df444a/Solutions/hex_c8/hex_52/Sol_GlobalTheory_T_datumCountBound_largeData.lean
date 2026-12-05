-- Prove2me | solution 1 for GlobalTheory.T.datumCountBound_largeData
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:43:49.045412+00:00
-- url     : https://prove2.me/submissions/bf463ed1-a415-4336-90af-48ea385bd4f0

import Mathlib
import Definitions.hex_4b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumCountBoundLargeData
import Definitions.hex_eb.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfCountAtOf
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_74.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumCountBoundLargeDataStatement
import Theorems.hex_8d.hex_5c.Thm_GlobalTheory_SumCount_DataCount_dataK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumCount GlobalTheory.SumSize
set_option maxHeartbeats 1000000
theorem solution : GlobalTheory.SumCount.DataK := by
  first | exact @GlobalTheory.SumCount.DataCount.dataK | exact GlobalTheory.SumCount.DataCount.dataK | (intros; apply GlobalTheory.SumCount.DataCount.dataK <;> assumption)
