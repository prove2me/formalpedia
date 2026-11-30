-- Prove2me | Theorems.hex_2c.hex_7a.Thm_SeymourMFMC_Binary_claim_5_10
-- name    : SeymourMFMC.Binary.claim_5_10
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:52:52.580414+00:00
-- url     : https://prove2.me/theorems/2c7ac7fa-2ffd-53e2-bcaa-ee49e6361f82
-- title:
--   Seymour (5.10): no element is initial
-- statement:
--   Let $\mathbf L$ be a minimal counterexample in the sense of (5.2)–(5.8) (the definition `MinCE`): a binary clutter with no $Q_6$ minor that does not pack, chosen with the minimality conditions of the paper, and write $\tau=\tau(\mathbf L)$. Then no $x\in E(\mathbf L)$ is initial, i.e. for each $x$ there is $y$ with $y\to x$.
--
--   The contrast with (4.6), where critical Mengerian binary clutters have initial elements, drives the proof.
--
--   **Formalization Note** Replicated clutters are expressed through weights; `MinCE` bundles the minimality conditions (5.2)–(5.8).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, p. 210, (5.10)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

/-- Seymour 1977, (5.10), p. 210: in a minimal counterexample no element is initial. -/
theorem claim_5_10 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (x : α) (hx : x ∈ ground L) : ¬ IsInitial L x := by sorry
end SeymourMFMC.Binary
