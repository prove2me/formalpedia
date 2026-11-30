-- Prove2me | Theorems.hex_35.hex_3e.Thm_TunnellMap_Examples41_emissionEqExec_iff
-- name    : TunnellMap.Examples41.emissionEqExec_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:57:03.71526+00:00
-- url     : https://prove2.me/theorems/353e272a-42b0-540e-9f03-9e0cfcb8f8cf
-- title:
--   Examples41: emission Eq Exec iff
-- statement:
--   The Examples41 construction uses the emission Eq Exec iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L106-L114
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L106-L114

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000

theorem TunnellMap.Examples41.emissionEqExec_iff (o : Option (IncidentRecord × GenState))
    (r : IncidentRecord) (st : GenState) :
    emissionEqExec o r st = true ↔ o = some (r, st) := by sorry
