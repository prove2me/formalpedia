-- Prove2me | Theorems.hex_13.hex_e6.Thm_TunnellMap_Examples41_keyEqExec_iff
-- name    : TunnellMap.Examples41.keyEqExec_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:57:03.024693+00:00
-- url     : https://prove2.me/theorems/13e67294-6b17-5609-a55e-12f0c1c2ec3f
-- title:
--   Examples41: key Eq Exec iff
-- statement:
--   The Examples41 construction uses the key Eq Exec iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L58-L61
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L58-L61

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000

theorem TunnellMap.Examples41.keyEqExec_iff (k₁ k₂ : DirectionKey) : keyEqExec k₁ k₂ = true ↔ k₁ = k₂ := by sorry
