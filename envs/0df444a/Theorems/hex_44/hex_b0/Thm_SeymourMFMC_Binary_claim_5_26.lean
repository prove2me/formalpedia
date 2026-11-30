-- Prove2me | Theorems.hex_44.hex_b0.Thm_SeymourMFMC_Binary_claim_5_26
-- name    : SeymourMFMC.Binary.claim_5_26
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:52:52.630008+00:00
-- url     : https://prove2.me/theorems/44b03756-8599-5f75-994f-c17ae487a64f
-- title:
--   Seymour (5.26): transitivity of $\sim$
-- statement:
--   Let $\mathbf L$ be a minimal counterexample in the sense of (5.2)–(5.8) (the definition `MinCE`): a binary clutter with no $Q_6$ minor that does not pack, chosen with the minimality conditions of the paper, and write $\tau=\tau(\mathbf L)$. If $Z_i,Z_j,Z_k$ are distinct classes, $u_i\in U_i^*$, $u_j\in U_j^*$, $u_k\in U_k^*$, $u_i\sim u_j$ and $u_j\sim u_k$, then $u_i\sim u_k$ (where $u\sim v$ means $u\Rightarrow v$ and $v\Rightarrow u$).
--
--   **Formalization Note** Replicated clutters are expressed through weights; `MinCE` bundles the minimality conditions (5.2)–(5.8).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, p. 217, (5.26)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

/-- Seymour 1977, (5.26), p. 217: if `i, j, k` are distinct, `uᵢ ∈ Uᵢ*`, `uⱼ ∈ Uⱼ*`, `u_k ∈ U_k*`,
`uᵢ ∼ uⱼ` and `uⱼ ∼ u_k`, then `uᵢ ∼ u_k`. -/
theorem claim_5_26 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj Zk : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hZk : Zk ∈ Zblocks L)
    (hij : Zi ≠ Zj) (hjk : Zj ≠ Zk) (hik : Zi ≠ Zk)
    (u v w : α) (hu : u ∈ Ustar L Zi) (hv : v ∈ Ustar L Zj) (hw : w ∈ Ustar L Zk)
    (huv : Imp L Zi u v) (hvu : Imp L Zj v u) (hvw : Imp L Zj v w) (hwv : Imp L Zk w v) :
    Imp L Zi u w ∧ Imp L Zk w u := by sorry
end SeymourMFMC.Binary
