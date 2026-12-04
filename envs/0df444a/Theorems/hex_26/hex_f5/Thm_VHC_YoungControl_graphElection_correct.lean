-- Prove2me | Theorems.hex_26.hex_f5.Thm_VHC_YoungControl_graphElection_correct
-- name    : VHC.YoungControl.graphElection_correct
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-03T17:15:35.632537+00:00
-- url     : https://prove2.me/theorems/26f51551-200c-5ffa-a131-6ccc26b85ae0
-- title:
--   Correctness of the graph-to-Young voter-control elections
-- statement:
--   Both explicit graph-to-election transformations preserve controlled membership on all instances, including duplicated vertex entries, empty graphs and invalid inputs. The addable vertices become the addable voters. For deletion, the converse accommodates deletion of a supporter or of the preferred vertex voter.
-- source:
--   Fitzsimmons, Hemaspaandra, Hoover and Narváez, Very Hard Electoral Control Problems, Theorems 9 and 10, https://arxiv.org/abs/1811.05438. This implementation adds explicit ballot-balance and neighbor-test candidates, private singleton tests, and cyclic padding.

import Definitions.hex_69.hex_ed.Def_VHC_YoungGraphElection
open VHC VHC.YoungControl

theorem VHC.YoungControl.graphElection_correct : (∀ x, ISMemberAdd x ↔ CCAV true YoungWinner (graphAddElection x)) ∧
    (∀ x, ISMemberDelete x ↔ CCDV YoungWinner (graphDelElection x)) := by sorry
