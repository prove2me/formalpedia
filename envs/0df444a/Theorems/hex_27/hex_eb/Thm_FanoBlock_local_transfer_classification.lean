-- Prove2me | Theorems.hex_27.hex_eb.Thm_FanoBlock_local_transfer_classification
-- name    : FanoBlock.local_transfer_classification
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-29T11:35:40.087704+00:00
-- url     : https://prove2.me/theorems/27eb9e2d-32c9-51d7-b324-89b052e6e34a
-- title:
--   Local transfer and terminal relations of the six-edge ordered Fano block
-- statement:
--   Delete the port line of the ordered Fano plane. Give each vertex a colour from a set of pairs interchanged by an involution, with one distinguished anchor colour and at least one other pair. On an ordered edge $(x,y,z)$ a mark requires the mate of $z$ to equal $x$ or $y$; without a mark it requires $x\ne y$ or the mate of $z$ to equal $x$. Number the six edge marks by their bits from least significant first, in the order fixed in the definitions. Record each port as the anchor (0), its mate (1), or neither (2).
--
--   For all 64 masks, the ordinary input-to-output relation is the identity for mask 63; it omits only the two transitions between 0 and 1 for masks 30, 31, 45, 47, 55, 59, 61, and 62; otherwise it is full. With a free closing edge, every input type is possible except type 0 at mask 63. With a marked closing edge only type 1 is possible at masks 59 and 63; types 1 and 2 are possible at masks 31, 47, 55, 61, and 62; all three types are possible for every other mask. These are existential relations over seven vertex colours. No restriction to a finite alphabet is assumed.
-- source:
--   TradeCatLabs, P06, Ordered four-regular Fano chain, section 3 (complete local transfer classification), research revision ebb73b45440d942cd7b502b0edee1edd3120eb4b.

import Definitions.hex_60.hex_21.Def_FanoBlockTransfer

theorem FanoBlock.local_transfer_classification {α : Type} [DecidableEq α]
    (a b : α) (hab : b ≠ a) (m : BitVec 6) (i : Fin 3) (j : Fin 5) :
    FanoBlock.realizable a m i j ↔ FanoBlock.table m i j = true := by sorry
