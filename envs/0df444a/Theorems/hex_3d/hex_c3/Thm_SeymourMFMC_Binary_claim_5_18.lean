-- Prove2me | Theorems.hex_3d.hex_c3.Thm_SeymourMFMC_Binary_claim_5_18
-- name    : SeymourMFMC.Binary.claim_5_18
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:53:16.640069+00:00
-- url     : https://prove2.me/theorems/3dc3701b-be3a-5f39-ab0b-9385e28efd97
-- title:
--   Seymour (5.18): the contractions $\mathbf L/Z_i$
-- statement:
--   Let $\mathbf L$ be a minimal counterexample in the sense of (5.2)–(5.8) (the definition `MinCE`): a binary clutter with no $Q_6$ minor that does not pack, chosen with the minimality conditions of the paper, and write $\tau=\tau(\mathbf L)$. For each class $Z_i$, put $\mathbf L_i=\mathbf L/Z_i$ and $U_i=\{x\in E(\mathbf L)-Z:\{z\in Z:z\to x\}=Z_i\}$. Then $E(\mathbf L_i)=E(\mathbf L)-Z_i$, $\tau(\mathbf L_i)=\tau$, $\mathbf L_i$ is a critical Mengerian binary clutter, and $Z\cup U_i$ contains all initial elements of $\mathbf L_i$.
--
--   **Formalization Note** Replicated clutters are expressed through weights; `MinCE` bundles the minimality conditions (5.2)–(5.8).
-- source:
--   Seymour 1977, The Matroids with the Max-Flow Min-Cut Property, J. Combin. Theory Ser. B 23, 189-222, https://doi.org/10.1016/0095-8956(77)90031-4, pp. 213-214, (5.18)

import Mathlib
import Definitions.hex_7a.hex_89.Def_SMFC_Sec5
import Definitions.hex_7f.hex_f6.Def_SeymourMFMC_Binary_mb
import Definitions.hex_f9.hex_b3.Def_SeymourMFMC_Binary_IsCircuit

namespace SeymourMFMC.Binary

/-- Seymour 1977, (5.18), p. 213: for each class `Zᵢ`, `E(Lᵢ) = E(L) − Zᵢ` and `τ(Lᵢ) = τ` where
`Lᵢ = L/Zᵢ`; `Lᵢ` is a critical Mengerian binary clutter, and `Z ∪ Uᵢ` contains all its initial
elements. -/
theorem claim_5_18 {α : Type*} [DecidableEq α] (L : Finset (Finset α)) (hL : MinCE L)
    (Zi : Finset α) (hZi : Zi ∈ Zblocks L) :
    ground (contraction L Zi) = ground L \ Zi ∧ tau (contraction L Zi) = tau L ∧
      IsClutter (contraction L Zi) ∧ IsBinary (contraction L Zi) ∧
      IsMengerian (contraction L Zi) ∧ IsCritical (contraction L Zi) ∧
      ∀ x, IsInitial (contraction L Zi) x → x ∈ Zset L ∪ Ublock L Zi := by sorry
end SeymourMFMC.Binary
