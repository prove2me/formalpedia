-- Prove2me | Theorems.hex_23.hex_c2.Thm_TunnellMap_LagrangeGaussTests_tie_pos_five_halves
-- name    : TunnellMap.LagrangeGaussTests.tie_pos_five_halves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:22:34.358523+00:00
-- url     : https://prove2.me/theorems/23c26b4c-21b1-5ea7-92f5-db24ea5417ce
-- title:
--   Lagrange Gauss Tests: tie pos five halves
-- statement:
--   Positive tie `5/2` against a larger denominator: `10 / 4 = 5/2` rounds to
--   `2`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L39-L39
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L39-L39

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests

theorem TunnellMap.LagrangeGaussTests.tie_pos_five_halves : nearestQuot 10 4 = 2 := by sorry
