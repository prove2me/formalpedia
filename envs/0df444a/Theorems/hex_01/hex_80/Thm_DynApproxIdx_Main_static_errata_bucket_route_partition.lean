-- Prove2me | Theorems.hex_01.hex_80.Thm_DynApproxIdx_Main_static_errata_bucket_route_partition
-- name    : DynApproxIdx.Main.static_errata_bucket_route_partition
-- status  : Proved
-- author  : @pcharalampo
-- created : 2026-12-18T08:43:26.107435+00:00
-- url     : https://prove2.me/theorems/0180cdef-159f-5481-bbae-0bf4bcffffc9
-- title:
--   Exact weighted routing of static errata buckets
-- statement:
--   For the existing static bucket table, sort entries by a supplied numeric tag, group equal tags and build the specified weight-median tree. Show that the payloads of the lower, equal and upper handles returned by its concrete routing routine are permutations of the corresponding three filters of the original input. Repeated records retain their multiplicities. The route takes at most $1+\lfloor\log_2(\max(1,n))\rfloor$ comparisons for $n$ entries and emits at most two lower or upper group handles per comparison.
-- source:
--   P. Charalampopoulos, J. Ellert and J. Radoszewski, Dynamic Approximate Text Indexing, manuscript Section 7, Fact fct:kerrata_props and Remark static_improvement (s7_dynamic_errata.tex, lines 50–69 and 216–228). Auxiliary construction for the private index service, https://prove2.me/theorems/02c2f1bc-3c29-5fd7-a878-a7caa18ef24b. The concrete weighted routing and table construction are the registered DynApproxIdx_Main_StaticErrataBuckets and DynApproxIdx_Main_ErrataGroupRouting definitions.

import Definitions.hex_12.hex_2e.Def_DynApproxIdx_Main_StaticErrataBuckets

theorem DynApproxIdx.Main.static_errata_bucket_route_partition
    (tag : DynApproxIdx.Main.ErrataBuckets.Entry → ℕ)
    (db : List DynApproxIdx.Main.ErrataBuckets.Entry) (key : ℕ) :
    let bs := DynApproxIdx.Main.ErrataBuckets.bins tag db
    let route := DynApproxIdx.Main.ErrataBuckets.splitAt bs key
    let payload := fun parts : List DynApproxIdx.Main.GroupRouting.Piece => parts.flatMap fun part =>
      DynApproxIdx.Main.ErrataBuckets.grouped bs (DynApproxIdx.Main.GroupRouting.members part)
    let equal := route.equal.toList.flatMap fun item => DynApproxIdx.Main.ErrataBuckets.contentsOf bs item.1
    (payload route.lower).Perm (db.filter fun entry => decide (tag entry < key)) ∧
    equal.Perm (db.filter fun entry => decide (tag entry = key)) ∧
    (payload route.upper).Perm (db.filter fun entry => decide (key < tag entry)) ∧
    route.steps ≤ Nat.log 2 db.length+1 ∧ route.lower.length+route.upper.length ≤ 2*route.steps := by sorry
