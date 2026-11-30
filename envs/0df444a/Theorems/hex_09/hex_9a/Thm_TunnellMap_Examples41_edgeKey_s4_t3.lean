-- Prove2me | Theorems.hex_09.hex_9a.Thm_TunnellMap_Examples41_edgeKey_s4_t3
-- name    : TunnellMap.Examples41.edgeKey_s4_t3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T15:28:29.942788+00:00
-- url     : https://prove2.me/theorems/099a80ce-14b5-574d-bfb0-87606aa98b47
-- title:
--   Examples41: edge Key s4 t3
-- statement:
--   The Examples41 construction uses the edge Key s4 t3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41Residual.lean#L381-L388
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41Residual.lean#L381-L388

import Definitions.hex_99.hex_58.Def_TunnellMap_Examples41
import Definitions.hex_bc.hex_39.Def_TunnellMap_Examples41Residual
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
set_option maxRecDepth 10000

theorem TunnellMap.Examples41.edgeKey_s4_t3 : representativeEdgeKey s4 t3 = key41 5 1 (-1) 1 := by sorry
