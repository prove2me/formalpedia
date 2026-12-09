-- Prove2me | Theorems.hex_43.hex_2f.Thm_DynApproxIdx_Main_weighted_errata_payload_sizes
-- name    : DynApproxIdx.Main.weighted_errata_payload_sizes
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:36:18.709396+00:00
-- url     : https://prove2.me/theorems/432fa1c6-a594-5e3c-a7e1-f2a3bb0ccbc4
-- title:
--   Population bounds for the actual dictionaries returned by weighted routing
-- statement:
--   The actual lower and upper dictionary payloads of a weighted search are a permutation of the concatenation of the comparison packets. Packet i contains at most two dictionaries, each of population at most the initial population divided by 2^i. The equal bucket has population at most the same bound at the last comparison.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, weighted errata search.

import Definitions.hex_02.hex_07.Def_DynApproxIdx_Main_WeightedPayloadTrace

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.ErrataRankTrace DynApproxIdx.Main.BatchedErrata DynApproxIdx.Main.StaticCatalogs DynApproxIdx.Main.WeightedPayloadTrace DynApproxIdx.Main.GroupRouting DynApproxIdx.Main.WeightedGroups

theorem weighted_errata_payload_sizes (xs : List Entry) (tag : Entry → ℕ) (q : ℕ) :
    let bs := bins tag xs
    let h := splitAt bs q
    let pk := packets bs q
    pk.flatten.Perm (payloads bs h.lower ++ payloads bs h.upper) ∧
    pk.length = h.steps ∧
    (∀ i (hi : i<pk.length), pk[i].length≤2 ∧
      ∀ db∈pk[i], db.length*2^i ≤ xs.length) ∧
    (∀ a∈h.equal.toList, (contentsOf bs a.1).length * 2^(pk.length-1) ≤ xs.length) ∧
    (xs≠[] → 2^(pk.length-1) ≤ xs.length) := by sorry
end DynApproxIdx.Main
