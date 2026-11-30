-- Prove2me | Theorems.hex_1d.hex_af.Thm_TunnellMap_Examples41_da_first_step_consumes_generated_record
-- name    : TunnellMap.Examples41.da_first_step_consumes_generated_record
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:14:18.359748+00:00
-- url     : https://prove2.me/theorems/1dafac08-2efb-5112-951f-d4c033811b0b
-- title:
--   Examples41: da first step consumes generated record
-- statement:
--   **DA consumption.**  For any frame family whose value at `s2` is `frame41`,
--   one deferred-acceptance step consumes exactly one generated record: it stores
--   the advanced generator state for `s2`, holds the whole record — hence its sign
--   — at the record's target, and records it as the assignment of `s2`.  No
--   preference list is read.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L291-L305
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/Examples41GeneratorRun.lean#L291-L305

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_7a.hex_8d.Def_TunnellMap_Examples41Generator
import Definitions.hex_ce.hex_0b.Def_TunnellMap_RecordDeferredAcceptance
import Definitions.hex_d8.hex_f6.Def_TunnellMap_Examples41GeneratorRun
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open OrderedGenerator BlockGen RecordDA
set_option maxRecDepth 100000

theorem TunnellMap.Examples41.da_first_step_consumes_generated_record
    (frames : FrameFamily 41) (hf : frames s2 = frame41) :
    ∃ E : DARun 41, step frames daRun0 = some E ∧
      E.queue = [] ∧
      E.gen s2 = ⟨6, [genRecord2]⟩ ∧
      E.assigned s2 = some genRecord1 ∧
      E.held genRecord1.target = some (s2, genRecord1) := by sorry
