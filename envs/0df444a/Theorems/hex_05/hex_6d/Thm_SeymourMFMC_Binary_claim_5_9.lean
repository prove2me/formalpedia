-- Prove2me | Theorems.hex_05.hex_6d.Thm_SeymourMFMC_Binary_claim_5_9
-- name    : SeymourMFMC.Binary.claim_5_9
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:52:52.236187+00:00
-- url     : https://prove2.me/theorems/056de018-438e-52f4-9327-9c52814bacfb
-- title:
--   Seymour (5.9): an odd-parity blocker member avoiding $x$
-- statement:
--   Let $\mathbf L$ be a minimal counterexample in the sense of (5.2)–(5.8) (the definition `MinCE`): a binary clutter with no $Q_6$ minor that does not pack, chosen with the minimality conditions of the paper, and write $\tau=\tau(\mathbf L)$. Then for each $x\in E(\mathbf L)$ there is $B\in b(\mathbf L)$ with $x\notin B$ and
--
--   $$|B|\equiv\tau-1\pmod 2.$$
--
--   This parity fact is the source of every contradiction in Section 5.
--
--   **Formalization Note** Replicated clutters are expressed through weights; `MinCE` bundles the minimality conditions (5.2)–(5.8).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, p. 210, (5.9)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

/-- Seymour 1977, (5.9), p. 210: in a minimal counterexample, for each `x ∈ E(L)` there exists
`B ∈ b(L)` with `x ∉ B` and `|B| ≡ τ(L) − 1 (mod 2)`. -/
theorem claim_5_9 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (x : α) (hx : x ∈ ground L) :
    ∃ B ∈ blocker L, x ∉ B ∧ B.card % 2 ≠ tau L % 2 := by sorry
end SeymourMFMC.Binary
