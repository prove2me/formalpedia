-- Prove2me | Theorems.hex_34.hex_94.Thm_TunnellMap_Examples41_generator_exhausted
-- name    : TunnellMap.Examples41.generator_exhausted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:05:27.647257+00:00
-- url     : https://prove2.me/theorems/34947a8e-3af8-5207-9bfa-0414d232b42a
-- title:
--   Examples41: generator exhausted
-- statement:
--   Exhaustion, proved from the outer-loop bound.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L260-L261
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L260-L261

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000

theorem TunnellMap.Examples41.generator_exhausted : advance s2 frame41 ⟨21, []⟩ = none := by sorry
