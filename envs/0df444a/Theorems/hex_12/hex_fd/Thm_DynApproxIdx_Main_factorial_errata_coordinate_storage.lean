-- Prove2me | Theorems.hex_12.hex_fd.Thm_DynApproxIdx_Main_factorial_errata_coordinate_storage
-- name    : DynApproxIdx.Main.factorial_errata_coordinate_storage
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:56:44.009877+00:00
-- url     : https://prove2.me/theorems/12fd3c5b-ee7b-59fc-92a2-0bc27dcf4cd8
-- title:
--   Factorial per-identifier coordinate storage for the actual prepared prefix-search indexes
-- statement:
--   In the entire concrete prepared edit or Hamming index, the number of coordinates owned by an identifier is exactly its multiplicity in the actual catalog lists. That number times k! is at most its input multiplicity times 196^k L^k whenever L bounds k and the binary dictionary rank. The bound is uniform over the allowed query length.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2 and Corollary 6.10, static memory and deletion cost.

import Definitions.hex_04.hex_3b.Def_DynApproxIdx_Main_StaticCatalogWork

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.StaticCatalogs DynApproxIdx.Main.SubstitutionCoordinates DynApproxIdx.Main.StaticBucketStorage DynApproxIdx.Main.ErrataRankCharge DynApproxIdx.Main.StaticCatalogWork DynApproxIdx.Main.IndexedErrata

theorem factorial_errata_coordinate_storage (substitutions : Bool) (k m id : ℕ) (xs : List Entry) (L : ℕ)
    (hk : k≤L) (hL : rank xs.length≤L) :
    let coordsFor := if substitutions then coordsH else coords
    (coordsFor k m xs id).length=storage id (fun _ => 1) (prepareFor substitutions k m xs) ∧
    (coordsFor k m xs id).length * k.factorial ≤ copiesOf id xs * (196^k*L^k) := by sorry
end DynApproxIdx.Main
