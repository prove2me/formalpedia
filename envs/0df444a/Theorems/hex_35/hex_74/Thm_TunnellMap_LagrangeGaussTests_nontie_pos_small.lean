-- Prove2me | Theorems.hex_35.hex_74.Thm_TunnellMap_LagrangeGaussTests_nontie_pos_small
-- name    : TunnellMap.LagrangeGaussTests.nontie_pos_small
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:54:47.580233+00:00
-- url     : https://prove2.me/theorems/357487da-05b5-5e7f-84a1-114052b7158f
-- title:
--   Lagrange Gauss Tests: nontie pos small
-- statement:
--   Positive non-tie `3/5 = 0.6`: rounds up to `1`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L47-L47
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L47-L47

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests

theorem TunnellMap.LagrangeGaussTests.nontie_pos_small : nearestQuot 3 5 = 1 := by sorry
