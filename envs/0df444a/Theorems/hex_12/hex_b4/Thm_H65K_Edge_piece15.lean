-- Prove2me | Theorems.hex_12.hex_b4.Thm_H65K_Edge_piece15
-- name    : H65K.Edge.piece15
-- status  : Proved
-- author  : @Johan Mercedes
-- created : 2026-10-28T07:51:27.157722+00:00
-- url     : https://prove2.me/theorems/12b45f8c-92e3-43fe-99ac-412f2b4bdc66
-- title:
--   Horizontal boundary interval check 15 at height 65000
-- statement:
--   Here $E$ is the generated horizontal boundary data, and $P_{15}$ is the Arda interval checker for piece 15 of its 41-piece partition.
--
--   $$P_{15}(E)=\mathrm{true}$$
--
--   The theorem is a finite rational arithmetic certificate used in the zero-count argument.
-- source:
--   https://github.com/DrMurphyIsIn/Arda/blob/af4fde8972eb6d4e78c7d9a95933b18b81adf52d/telperion/examples/zeta_reflection/lean/H11K_EdgeSplit.lean

import Definitions.hex_a4.hex_72.Def_ArdaRH65K_Edge65000Data
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open Arb4 Arb4.Q H65K.Edge

theorem H65K.Edge.piece15 :
    H11K.pieceJ E 15 = true := by sorry
