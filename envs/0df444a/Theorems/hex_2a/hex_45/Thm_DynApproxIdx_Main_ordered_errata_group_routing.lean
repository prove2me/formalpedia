-- Prove2me | Theorems.hex_2a.hex_45.Thm_DynApproxIdx_Main_ordered_errata_group_routing
-- name    : DynApproxIdx.Main.ordered_errata_group_routing
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T15:59:23.464076+00:00
-- url     : https://prove2.me/theorems/2a458912-a834-5d0f-90c5-cb071d12e7bd
-- title:
--   Weighted routing into lower, equal and upper errata groups
-- statement:
--   An actual comparison search in the weighted hierarchy partitions every sorted group key below, equal to or above an arbitrary query, including missing keys. Its output consists of subtree handles and singletons, at most two per comparison. For a successfully located middle item of weight w, w times two to the number of comparisons is at most twice the total weight. The logarithmic comparison bound also holds when the key is absent.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2; Cole, Gottlieb and Lewenstein, STOC 2004, Section 3 (weighted group queries).

import Definitions.hex_9d.hex_41.Def_DynApproxIdx_Main_ErrataGroupRouting

namespace DynApproxIdx.Main
open DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.GroupRouting

theorem ordered_errata_group_routing (xs : List Item) (pos : ∀ x∈xs, 0 < x.2)
    (sorted : xs.Pairwise fun i j => i.1 < j.1) (q : ℕ) :
    let t := build (Nat.log 2 (mass xs)+1) xs
    let r := route q t
    r.lower.flatMap members ++ r.equal.toList ++ r.upper.flatMap members = xs ∧
    (∀ i∈r.lower.flatMap members, i.1 < q) ∧ (∀ i∈r.equal.toList, i.1 = q) ∧
    (∀ i∈r.upper.flatMap members, q < i.1) ∧
    r.lower.length + r.upper.length ≤ 2*r.steps ∧
    (∀ i∈r.equal.toList, i.2*2^r.steps ≤ 2*mass xs) ∧
    2^r.steps ≤ max 1 (2*mass xs) := by sorry
end DynApproxIdx.Main
