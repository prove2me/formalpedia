-- Prove2me | Theorems.hex_2e.hex_d6.Thm_TunnellMap_Examples41_odd41
-- name    : TunnellMap.Examples41.odd41
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:30:53.572168+00:00
-- url     : https://prove2.me/theorems/2ed6d4c5-ae8b-593c-80b0-4713b798a3a3
-- title:
--   Examples41: odd41
-- statement:
--   `41` is odd.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean#L37-L37
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/N41Preferences.lean#L37-L37

import Definitions.hex_42.hex_f7.Def_TunnellMap_KernelFullMap
import Definitions.hex_da.hex_a8.Def_TunnellMap_N41Representations
import Definitions.hex_2d.hex_66.Def_TunnellMap_N41Preferences
set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen OrderedGenerator
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000

theorem TunnellMap.Examples41.odd41 : Odd (41 : ℤ) := by sorry
