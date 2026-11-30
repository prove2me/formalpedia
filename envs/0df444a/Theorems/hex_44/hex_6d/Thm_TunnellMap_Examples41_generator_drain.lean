-- Prove2me | Theorems.hex_44.hex_6d.Thm_TunnellMap_Examples41_generator_drain
-- name    : TunnellMap.Examples41.generator_drain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:05:21.256266+00:00
-- url     : https://prove2.me/theorems/446d376b-bba1-54b3-ab4f-0fa57ad86e27
-- title:
--   Examples41: generator drain
-- statement:
--   The driver loop of the generator reproduces that trace.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L248-L252
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L248-L252

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000

theorem TunnellMap.Examples41.generator_drain :
    drain s2 frame41 GenState.initial =
      [genRecord1, genRecord2, genRecord3, genRecord4] := by sorry
