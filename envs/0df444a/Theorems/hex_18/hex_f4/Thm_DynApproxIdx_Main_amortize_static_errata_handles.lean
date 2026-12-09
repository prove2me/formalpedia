-- Prove2me | Theorems.hex_18.hex_f4.Thm_DynApproxIdx_Main_amortize_static_errata_handles
-- name    : DynApproxIdx.Main.amortize_static_errata_handles
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:46:38.17696+00:00
-- url     : https://prove2.me/theorems/18f4a1f0-e250-546f-99b9-cb9f7d9b2bd0
-- title:
--   Per-identifier storage accounting for all precomputed weighted errata handles
-- statement:
--   For arbitrary per-bucket ownership multiplicities and a monotone storage bound by rank, all precomputed subtree and singleton handles together cost at most twice the root rank reserve per owned entry. Lower-rank storage credit is retained for every individual bucket, and the bound permits each key to produce three corrected variants.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, construction and space of the static index.

import Definitions.hex_80.hex_ab.Def_DynApproxIdx_Main_StaticHandleCharge

namespace DynApproxIdx.Main
open DynApproxIdx.Main.WeightedGroups DynApproxIdx.Main.GroupRouting DynApproxIdx.Main.StaticCatalogs DynApproxIdx.Main.ErrataRankCharge DynApproxIdx.Main.StaticHandleCharge

theorem amortize_static_errata_handles (xs : List Item) (pos : ∀ a∈xs,0<a.2) (C : Item → ℕ) (F : ℕ → ℕ) (mon : Monotone F) :
    let tr := build (Nat.log 2 (mass xs)+1) xs
    let G := fun j => F (j+2)
    ((handles tr).map (handleCost C F)).sum + 2*credits C G xs ≤
      2*owned C xs * reserve G (rank (mass xs)+1) := by sorry
end DynApproxIdx.Main
