-- Prove2me | Theorems.hex_3d.hex_a5.Thm_SupportDagIndex_nonempty_support_reachability
-- name    : SupportDagIndex.nonempty_support_reachability
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T13:09:55.118715+00:00
-- url     : https://prove2.me/theorems/3da51dc5-0e2c-5d73-8695-bf930d0fa08f
-- title:
--   Nonempty-support reachability via heavy-edge jump tables
-- statement:
--   Given a finite binary directed acyclic graph with s nodes, supports drawn from n variables, disjoint child supports whose union is the parent support, and an injective topological numbering increasing from parent to child, pick a variable x in the nonempty support of a target node p. At each internal node choose a child of maximum support size as the heavy child. Precompute the 2^k-th heavy descendant for 0≤k<⌊log₂(s+1)⌋+1. Starting at r, use descending jump-table scans that retain exactly descendants containing x whose topological number does not exceed that of p; then continue via an eligible child. The open claim is that the stated finite-fuel algorithm returns true if and only if r reaches the specific node p, and makes at most 2+(⌊log₂(n+1)⌋+2)·(2(⌊log₂(s+1)⌋+1)+4) charged support-membership and numbering comparisons. Node identity is checked: support inclusion by itself is not reachability. The bound assumes the jump table is already available, charges a comparison-oracle cost, and does not include constructing support sets. The jump table contains s(⌊log₂(s+1)⌋+1) optional node-index entries; a direct support bit table may use sn bits. This addresses only syntactic nonempty-support reachability, not polynomial equivalence, general CNFs or novelty. The proposition is open and no proof is submitted.
-- source:
--   Research candidate events P06:389–390; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4; research-archive/math-seats/live/2026-11-30/P06v220261130T030945Z01-P06v220261130T030945Z01.jsonl line 1.

import Definitions.hex_1a.hex_5c.Def_Def_SupportDagIndex

theorem SupportDagIndex.nonempty_support_reachability : SupportDagIndex.FullStatement := by sorry
