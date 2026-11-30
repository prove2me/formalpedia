-- Prove2me | Theorems.hex_05.hex_c2.Thm_TunnellMap_LagrangeGaussTests_lgQuot_nontie_neg
-- name    : TunnellMap.LagrangeGaussTests.lgQuot_nontie_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:00:42.405049+00:00
-- url     : https://prove2.me/theorems/05c24251-5fc8-5aa3-93b2-b2ee53b83299
-- title:
--   Lagrange Gauss Tests: lg Quot nontie neg
-- statement:
--   A negative non-tie at vector level: `⟨u,v⟩ / ⟨u,u⟩ = -3/5`.
--
--   Source: https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L78-L78
-- source:
--   https://github.com/GrgAakash/tunnell-two-to-one-map/blob/d888a7c73c0ef1695dab8c48ccde629fbebb2d46/TunnellMap/LagrangeGaussTests.lean#L78-L78

import Definitions.hex_24.hex_5b.Def_TunnellMap_KernelGenerator
import Definitions.hex_89.hex_5f.Def_TunnellMap_LagrangeGaussTests
set_option autoImplicit true
open TunnellMap
open TunnellMap.LagrangeGaussTests

theorem TunnellMap.LagrangeGaussTests.lgQuot_nontie_neg : lgQuot ⟨1, 2, 0⟩ ⟨-1, -1, 0⟩ = -1 := by sorry
