-- Prove2me | solution 1 for TunnellN41.card_BRep_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:44:59.588225+00:00
-- url     : https://prove2.me/submissions/67f1ca02-4628-45f0-88bd-051327b9862c

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
import Theorems.hex_a4.hex_b4.Thm_TunnellMap_Examples41_card_BRep_41


set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41
namespace TunnellN41
theorem _root_.solution : Nat.card (BRep 41) = 32 := by
  classical
  rw [Nat.card_congr (bEquiv 41), Nat.card_eq_fintype_card]
  exact TunnellMap.Examples41.card_BRep_41
end TunnellN41
