-- Prove2me | Theorems.hex_08.hex_e5.Thm_TunnellMap_Examples41_generator_full_trace
-- name    : TunnellMap.Examples41.generator_full_trace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:57:02.793554+00:00
-- url     : https://prove2.me/theorems/08e53b6c-34b0-54fe-bd8d-afe85b6ce13b
-- title:
--   Examples41: generator full trace
-- statement:
--   The complete trace emitted for `s2`: the four records of the manuscript's
--   preference row for `s2`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L241-L245
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L241-L245

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000

theorem TunnellMap.Examples41.generator_full_trace :
    fullTrace s2 frame41 = [genRecord1, genRecord2, genRecord3, genRecord4] := by sorry
