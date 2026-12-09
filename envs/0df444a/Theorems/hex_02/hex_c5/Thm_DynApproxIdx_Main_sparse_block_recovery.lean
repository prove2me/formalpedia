-- Prove2me | Theorems.hex_02.hex_c5.Thm_DynApproxIdx_Main_sparse_block_recovery
-- name    : DynApproxIdx.Main.sparse_block_recovery
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T13:42:46.351152+00:00
-- url     : https://prove2.me/theorems/02c5ce08-1473-5b4d-a638-f583245d8a99
-- title:
--   Marked-block recovery enumerates every occurrence once using at most two block visits per occurrence
-- statement:
--   Suppose starts are bounded by the text length, the pattern length is positive, and each true start is a seed or has a later start less than one pattern length away. A sound extended-block search covers every occurrence in its center and returns only starts whose center is at most two blocks to its right. The descending marked-block procedure reports exactly the true starts without duplicates. With N true starts it visits at most 2N blocks and the sum of all the extended-block hit counts is at most 3N.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9, Reporting all approximate occurrences, lines 1954–75.

import Definitions.hex_17.hex_58.Def_DynApproxIdx_Main_AnchorRecovery

namespace DynApproxIdx.Main

theorem sparse_block_recovery (t m : ℕ) (A seeds : Finset ℕ) (raw : ℕ → Finset ℕ)
    (h : RecoveryGeometry t m A seeds raw) :
    let order := recoveryOrder t m seeds raw
    let out := recoveryOutput t m seeds raw
    out.Nodup ∧ (∀ a, a ∈ out ↔ a ∈ A) ∧ order.length ≤ 2 * A.card ∧
      (∑ i ∈ order.toFinset, (raw i).card) ≤ 3 * A.card := by sorry

end DynApproxIdx.Main
