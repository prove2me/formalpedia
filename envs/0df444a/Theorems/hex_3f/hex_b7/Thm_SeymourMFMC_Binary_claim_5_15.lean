-- Prove2me | Theorems.hex_3f.hex_b7.Thm_SeymourMFMC_Binary_claim_5_15
-- name    : SeymourMFMC.Binary.claim_5_15
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:54:01.773794+00:00
-- url     : https://prove2.me/theorems/3fb7a25c-bfb0-5d40-b857-fa52f4bb1aaa
-- title:
--   Seymour (5.15): four-element circuits across two classes
-- statement:
--   Let $\mathbf L$ be a minimal counterexample in the sense of (5.2)–(5.8) (the definition `MinCE`): a binary clutter with no $Q_6$ minor that does not pack, chosen with the minimality conditions of the paper, and write $\tau=\tau(\mathbf L)$. If $Z_i\ne Z_j$ are classes, $Z_i=\langle x_i\rangle\cup\langle y_i\rangle$ and $Z_j=\langle x_j\rangle\cup\langle y_j\rangle$, then $\{x_i,y_i,x_j,y_j\}$ is a circuit of $\mathbf L$.
--
--   **Formalization Note** Replicated clutters are expressed through weights; `MinCE` bundles the minimality conditions (5.2)–(5.8).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, p. 212, (5.15)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

/-- Seymour 1977, (5.15), p. 212: if `i ≠ j`, `Zᵢ = ⟨xᵢ⟩ ∪ ⟨yᵢ⟩` and `Zⱼ = ⟨xⱼ⟩ ∪ ⟨yⱼ⟩`, then
`{xᵢ, yᵢ, xⱼ, yⱼ}` is a circuit. -/
theorem claim_5_15 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi Zj : Finset α) (hZi : Zi ∈ Zblocks L) (hZj : Zj ∈ Zblocks L) (hij : Zi ≠ Zj)
    (xi yi xj yj : α) (hxi : xi ∈ Zi) (hyi : yi ∈ Zi) (hxyi : yi ∉ point L xi)
    (hxj : xj ∈ Zj) (hyj : yj ∈ Zj) (hxyj : yj ∉ point L xj) :
    IsCircuit L {xi, yi, xj, yj} := by sorry
end SeymourMFMC.Binary
