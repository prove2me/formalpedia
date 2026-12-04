-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_exercise8_5_v3
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-04T07:26:17.294498+00:00
-- url     : https://prove2.me/submissions/b92df6a1-dca5-485d-81af-ab03dbc51718

import Definitions.hex_67.hex_48.Def_Kyprianou_Ch08_StageCFoundation_F
import Theorems.hex_45.hex_ff.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_i_v2
import Theorems.hex_3a.hex_c9.Thm_Kyprianou_Ch08_StageB_part_exercise8_5_ii_v3
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution : Kyprianou.Ch08.StageB.sourceCertificate_exercise8_5_v3 :=
  ⟨Kyprianou.Ch08.StageB.part_exercise8_5_i_v2,
   Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3⟩
