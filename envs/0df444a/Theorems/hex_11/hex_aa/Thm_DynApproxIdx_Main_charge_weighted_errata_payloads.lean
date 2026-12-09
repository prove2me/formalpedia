-- Prove2me | Theorems.hex_11.hex_aa.Thm_DynApproxIdx_Main_charge_weighted_errata_payloads
-- name    : DynApproxIdx.Main.charge_weighted_errata_payloads
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:38:32.341018+00:00
-- url     : https://prove2.me/theorems/11aa0b5a-5fb2-5243-8018-eb937eed839c
-- title:
--   Amortized rank cost of the actual weighted errata payloads
-- statement:
--   For any monotone work bound on dictionary rank, sum the charges of the actual lower and upper payloads, allowing every payload to triple in size. After reserving all ranks strictly below the continuing equal bucket, the sum is bounded by two copies of the initial rank reserve, with a two-rank allowance for edits.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, accounting for the weighted search and corrected keys.

import Definitions.hex_7a.hex_0d.Def_DynApproxIdx_Main_ErrataRankCharge

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.ErrataRankTrace DynApproxIdx.Main.BatchedErrata DynApproxIdx.Main.StaticCatalogs DynApproxIdx.Main.WeightedPayloadTrace DynApproxIdx.Main.GroupRouting DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.ErrataRankCharge

theorem charge_weighted_errata_payloads (xs : List Entry) (tag : Entry → ℕ) (q D : ℕ) (F : ℕ → ℕ) (mon : Monotone F)
    (child : D=0 ∨ ∃ a∈(splitAt (bins tag xs) q).equal.toList, D≤(contentsOf (bins tag xs) a.1).length) :
    let bs := bins tag xs
    let h := splitAt bs q
    let costs := (payloads bs h.lower ++ payloads bs h.upper).map (charge F)
    let G := fun j => F (j+2)
    costs.sum + 2*reserve G (rank D) ≤ 2*reserve G (rank xs.length+1) := by sorry
end DynApproxIdx.Main
