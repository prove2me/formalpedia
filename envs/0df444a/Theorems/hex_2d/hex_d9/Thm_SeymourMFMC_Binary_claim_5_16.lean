-- Prove2me | Theorems.hex_2d.hex_d9.Thm_SeymourMFMC_Binary_claim_5_16
-- name    : SeymourMFMC.Binary.claim_5_16
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:54:02.763675+00:00
-- url     : https://prove2.me/theorems/2dd94e69-cae3-5f41-b86e-7228e5f63a7e
-- title:
--   Seymour (5.16): members have at least three elements
-- statement:
--   Let $\mathbf L$ be a minimal counterexample in the sense of (5.2)–(5.8) (the definition `MinCE`): a binary clutter with no $Q_6$ minor that does not pack, chosen with the minimality conditions of the paper, and write $\tau=\tau(\mathbf L)$. Then $|A|\ge 3$ for each $A\in\mathbf L$.
--
--   **Formalization Note** Replicated clutters are expressed through weights; `MinCE` bundles the minimality conditions (5.2)–(5.8).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, p. 212, (5.16)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

/-- Seymour 1977, (5.16), p. 212: `|A| ≥ 3` for each `A ∈ L`. -/
theorem claim_5_16 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (A : Finset α) (hA : A ∈ L) : 3 ≤ A.card := by sorry
end SeymourMFMC.Binary
