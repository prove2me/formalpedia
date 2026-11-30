-- Prove2me | Theorems.hex_47.hex_c2.Thm_TunnellMap_Examples41_inverseByRerun_41
-- name    : TunnellMap.Examples41.inverseByRerun_41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:37:52.545368+00:00
-- url     : https://prove2.me/theorems/47c210db-7b50-5e0f-a1b2-cad1d16ec871
-- title:
--   Examples41: inverse By Rerun 41
-- statement:
--   **Inverse by rerun.**  Rerunning the machine on each of the four forward
--   values recovers the source it came from.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L137-L152
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Matching.lean#L137-L152

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.inverseByRerun_41 :
    inverseExec41 (residualMapExec41 s1) = s1 ∧
      inverseExec41 (residualMapExec41 s2) = s2 ∧
      inverseExec41 (residualMapExec41 s3) = s3 ∧
      inverseExec41 (residualMapExec41 s4) = s4 := by sorry
