-- Prove2me | Theorems.hex_1e.hex_79.Thm_DynApproxIdx_Main_factorial_two_sided_point_storage
-- name    : DynApproxIdx.Main.factorial_two_sided_point_storage
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T17:00:25.663169+00:00
-- url     : https://prove2.me/theorems/1e79677d-ef48-51cb-9c3c-ed1fc971aa3a
-- title:
--   Factorial space and deletion size for all concrete two-sided point planes
-- statement:
--   With unique original IDs, a deletion erases at most (392 L)^k/k! physical point rows over all budget planes. All point sets together contain at most that many points per original ID. This is proved for the actual physically enumerated deletion lists and concrete Hamming or edit point sets.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8.1 and Corollary 6.10, space and deletion-only updates.

import Definitions.hex_72.hex_10.Def_DynApproxIdx_Main_TwoSidedPointStorage

namespace DynApproxIdx.Main
open DynApproxIdx.Main.ErrataDivergence DynApproxIdx.Main.ErrataBuckets DynApproxIdx.Main.TerminalPairs DynApproxIdx.Main.SubstitutionCoordinates DynApproxIdx.Main.IndexedErrata DynApproxIdx.Main.NestingEdits DynApproxIdx.Main.NestingSubstitutions DynApproxIdx.Main.StaticBucketStorage DynApproxIdx.Main.ErrataRankCharge DynApproxIdx.Main.TwoSidedPointStorage

theorem factorial_two_sided_point_storage (substitutions : Bool) (ids : List ℕ) (left right : ℕ → Word) (m k L : ℕ)
    (unique : ids.Nodup) (hk : k≤L) (hl : rank ids.length ≤ L) :
    (∀ id, (erasures substitutions ids left right m k id).length*k.factorial ≤ 392^k*L^k) ∧
    (∑ i∈Finset.range (k+1),(planeFor substitutions ids left right m k i).length)*k.factorial ≤
      ids.length*(392^k*L^k) := by sorry
end DynApproxIdx.Main
