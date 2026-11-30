-- Prove2me | Theorems.hex_3d.hex_8f.Thm_TunnellMap_Examples41_daTrace_41_keys_signs
-- name    : TunnellMap.Examples41.daTrace_41_keys_signs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:35:14.119464+00:00
-- url     : https://prove2.me/theorems/3d8fd7ba-b33e-5d81-a050-fb2190f948e1
-- title:
--   Examples41: da Trace 41 keys signs
-- statement:
--   The keys and signs carried by the six proposals, named by the
--   manuscript's representative edge keys.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Trace.lean#L79-L87
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Trace.lean#L79-L87

import Definitions.hex_0e.hex_46.Def_TunnellMap_RecordTrace
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.daTrace_41_keys_signs :
    daEvents41.map (fun e => (e.key, e.sign)) =
      [(representativeEdgeKey s1 t1, -1), (representativeEdgeKey s2 t1, -1),
       (representativeEdgeKey s3 t4, 1), (representativeEdgeKey s4 t3, 1),
       (representativeEdgeKey s2 t4, -1), (representativeEdgeKey s2 t2, -1)] := by sorry
