-- Prove2me | Theorems.hex_10.hex_45.Thm_VHC_YoungControl_del_graph_reduction
-- name    : VHC.YoungControl.del_graph_reduction
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T17:01:26.519717+00:00
-- url     : https://prove2.me/theorems/10456e7a-4f6e-55d2-ae7f-3ea05b9e1beb
-- title:
--   Independent-Set-Member-Delete reduces to Young voter deletion
-- statement:
--   Independent-Set-Member-Delete polynomial-time many-one reduces to Young voter deletion in the nonunique-winner model with complete ballots. The reduction is on strings over the mission alphabet and must handle malformed input.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems, arXiv:1811.05438, Theorems 9–10 and appendix pp. 20–21. Supporting construction for the Young voter-control hardness reductions.

import Definitions.hex_fe.hex_0d.Def_VHC_YoungControlCheck
open VHC VHC.YoungControl

theorem VHC.YoungControl.del_graph_reduction : CookPvsNP.PolyReducible (langOf ISMemberDelete) (langOf (CCDV YoungWinner)) := by sorry
