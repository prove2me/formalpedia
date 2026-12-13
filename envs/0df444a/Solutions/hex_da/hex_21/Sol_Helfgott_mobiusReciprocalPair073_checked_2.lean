-- Prove2me | solution 2 for Helfgott.mobiusReciprocalPair073_checked
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T12:06:10.642561+00:00
-- url     : https://prove2.me/submissions/d9011908-39a7-40a5-b740-ce59f2228e3b

import Mathlib
import Definitions.hex_d6.hex_6e.Def_Helfgott_MobiusFiniteTable1200001
import Definitions.hex_53.hex_b2.Def_Helfgott_MobiusReciprocalTable1200001_Part18
open Helfgott
open Helfgott
set_option maxRecDepth 50000
theorem solution : mobiusReciprocalTreeCheck (mobiusTreeValue 16 mobiusTable1200001) 1000000000000 11815 1200001 9 1196032 (MobiusReciprocalTree.branch mobiusReciprocal1200001Block146 (MobiusReciprocalTree.leaf (-119400916) (-119400916) 0 0)) = true := by
  try intros
  first
  | rfl
  | decide
  | norm_num
  | simp
  | (dsimp only; first | rfl | decide | norm_num | simp)
  | omega
  | grind
  | aesop
