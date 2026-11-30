-- Prove2me | Theorems.hex_0e.hex_f5.Thm_TunnellMap_LagrangeGaussTests_tie_neg_three_halves
-- name    : TunnellMap.LagrangeGaussTests.tie_neg_three_halves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:23:36.031064+00:00
-- url     : https://prove2.me/theorems/0ef59dd5-ff3b-4233-b8e0-4af4e24c2434
-- title:
--   Lagrange Gauss Tests: tie neg three halves
-- statement:
--   Negative tie `-3/2`: rounds up to `-1`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L35-L35
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L35-L35

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests

theorem TunnellMap.LagrangeGaussTests.tie_neg_three_halves : nearestQuot (-3) 2 = -1 := by sorry
