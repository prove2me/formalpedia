-- Prove2me | Theorems.hex_1f.hex_83.Thm_DynApproxIdx_Main_frozen_anchor_point_deletions
-- name    : DynApproxIdx.Main.frozen_anchor_point_deletions
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:43:54.809358+00:00
-- url     : https://prove2.me/theorems/1f832aab-1262-5805-b09c-bf86e2523dfa
-- title:
--   Legal and exact range-tree point commands for real frozen-anchor retirement
-- statement:
--   The stable identifier stream from the measured directory contains only distinct live IDs. Decremental commands on the actual frozen plane are valid at every step and leave precisely the points belonging to the current post-edit live directory.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_ac.hex_c5.Def_DynApproxIdx_Main_FrozenAnchorPointDeletions

namespace DynApproxIdx.Main

open DynApproxIdx.Main.FrozenAnchorBlocks DynApproxIdx.Main.FrozenAnchorPointDeletions DynApproxIdx.Main.TerminalPairs

theorem frozen_anchor_point_deletions (b : Block) (ready : Ready b) (lost : List ℕ) (edits : List (Bool×ℕ))
    (kind : Bool) (texts : ℕ→List ℕ) (m k i : ℕ) :
    let changed:=advance b lost edits
    let plane:=tiles kind texts b m k i
    let updates:=mutations plane changed.retired
    changed.retired.Nodup ∧ (∀ id∈changed.retired,id∈activeIDs b.positions) ∧
    RRValidFrom (TerminalPairs.active plane (activeIDs b.positions)) updates ∧
    updates.foldl (fun T op=>op.apply T) (TerminalPairs.active plane (activeIDs b.positions))=
      TerminalPairs.active plane (activeIDs changed.block.positions) ∧
    updates.length=(changed.retired.map (fun id=>(copyIndices plane id).length)).sum := by sorry

end DynApproxIdx.Main
