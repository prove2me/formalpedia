-- Prove2me | Theorems.hex_17.hex_ee.Thm_TunnellMap_Examples41_genStateEqExec_iff
-- name    : TunnellMap.Examples41.genStateEqExec_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:56:52.563579+00:00
-- url     : https://prove2.me/theorems/17eea47f-00b8-5494-b8f2-b603880f9fd3
-- title:
--   Examples41: gen State Eq Exec iff
-- statement:
--   The Examples41 construction uses the gen State Eq Exec iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L92-L97
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L92-L97

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000

theorem TunnellMap.Examples41.genStateEqExec_iff (st₁ st₂ : GenState) :
    genStateEqExec st₁ st₂ = true ↔ st₁ = st₂ := by sorry
