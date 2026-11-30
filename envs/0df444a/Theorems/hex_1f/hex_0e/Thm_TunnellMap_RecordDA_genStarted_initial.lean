-- Prove2me | Theorems.hex_1f.hex_0e.Thm_TunnellMap_RecordDA_genStarted_initial
-- name    : TunnellMap.RecordDA.genStarted_initial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T16:12:41.570603+00:00
-- url     : https://prove2.me/theorems/1f0eecd0-efd9-45b9-beed-830718306ef8
-- title:
--   Record DA: gen Started initial
-- statement:
--   The Record DA construction uses the gen Started initial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/KernelPipeline.lean#L129-L131
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/KernelPipeline.lean#L129-L131

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_01.hex_82.Def_TunnellMap_ComputablePipeline
import Definitions.hex_40.hex_65.Def_TunnellMap_KernelPipeline
set_option autoImplicit true
open TunnellMap
open TunnellMap.RecordDA
open OrderedGenerator BlockGen
variable {n : ℤ}

theorem TunnellMap.RecordDA.genStarted_initial (sources : List (BResidual n)) :
    GenStarted (DARun.initial sources) := by sorry
