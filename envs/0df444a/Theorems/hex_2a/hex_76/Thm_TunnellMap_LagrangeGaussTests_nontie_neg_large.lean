-- Prove2me | Theorems.hex_2a.hex_76.Thm_TunnellMap_LagrangeGaussTests_nontie_neg_large
-- name    : TunnellMap.LagrangeGaussTests.nontie_neg_large
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:59:34.638402+00:00
-- url     : https://prove2.me/theorems/2a769e50-5c5b-5e5f-a29e-c17041e60157
-- title:
--   Lagrange Gauss Tests: nontie neg large
-- statement:
--   Negative non-tie `-7/5 = -1.4`: rounds up to `-1`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L62-L62
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L62-L62

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests

theorem TunnellMap.LagrangeGaussTests.nontie_neg_large : nearestQuot (-7) 5 = -1 := by sorry
