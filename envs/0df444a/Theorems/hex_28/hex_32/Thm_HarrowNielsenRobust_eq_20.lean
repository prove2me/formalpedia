-- Prove2me | Theorems.hex_28.hex_32.Thm_HarrowNielsenRobust_eq_20
-- name    : HarrowNielsenRobust.eq_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:04.824955+00:00
-- url     : https://prove2.me/theorems/28328d64-e42c-5416-be65-fed5cdc1b3a6
-- title:
--   Eq. (20) — a separable two-qubit gate is approximated by ≤ 16 $l$-bit product terms within $c2^{-l}$
-- statement:
--   There is a constant $c$ (independent of the gate, the qubits and $l$) such that for every separable two-qubit gate $\mathcal E$, every $l$ and all valid $l$-bit three-vectors $\vec s_A,\vec s_B$, there are $J\le16$ pairs of valid $l$-bit three-vectors $\vec s_A^j,\vec s_B^j$ and a probability distribution $(p_j)$ with each $p_j$ specified to $l$ bits such that
--   $$D\Big(\mathcal E\big(\tfrac{I+\vec s_A\cdot\vec\sigma}{2}\otimes\tfrac{I+\vec s_B\cdot\vec\sigma}{2}\big),\sum_jp_j\tfrac{I+\vec s_A^j\cdot\vec\sigma}{2}\otimes\tfrac{I+\vec s_B^j\cdot\vec\sigma}{2}\Big)\le c2^{-l}.\qquad(20)$$
--
--   Differences from the source:
--   - reading: each component / p_j "specified to l bits of precision" → an integer multiple of 2^{-l}; reason: l binary digits after the point
--   - encoding: "a constant c that does not depend on E, A or B" → ∃ c before ∀ E, l, s_A, s_B; reason: c uniform in the gate, the inputs and l, as the procedure requires (trap 8)
-- source:
--   arXiv:quant-ph/0301108v1, Eq. (20), p. 5

import Mathlib
import Definitions.hex_de.hex_d9.Def_HarrowNielsenRobust_Basic
import Definitions.hex_a6.hex_a4.Def_HarrowNielsenRobust_Simulation

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Eq. (20), arXiv:quant-ph/0301108v1, p. 5. There is a constant `c` such that for every separable
two-qubit gate `E`, every `l` and all valid `l`-bit three-vectors `s_A`, `s_B`, there are at most 16
pairs of valid `l`-bit three-vectors `s_A^j`, `s_B^j` and a probability distribution `p_j` with each
`p_j` specified to `l` bits such that
`D(E((I + s_A·σ)/2 ⊗ (I + s_B·σ)/2), ∑_j p_j (I + s_A^j·σ)/2 ⊗ (I + s_B^j·σ)/2) ≤ c 2^{-l}`. -/
theorem eq_20 :
    ∃ c : ℝ, ∀ E : MatrixMap (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsChannel E → IsSeparableOp E →
      ∀ (l : ℕ) (sA sB : Vec3), ValidVec l sA → ValidVec l sB →
        ∃ (J : ℕ) (_ : J ≤ 16) (p : Fin J → ℝ) (tA tB : Fin J → Vec3),
          (∀ j, 0 ≤ p j ∧ ∃ z : ℤ, p j = z / 2 ^ l) ∧ ∑ j, p j = 1 ∧
          (∀ j, ValidVec l (tA j) ∧ ValidVec l (tB j)) ∧
          traceDist (E (bloch sA ⊗ₖ bloch sB))
            (∑ j, ((p j : ℝ) : ℂ) • (bloch (tA j) ⊗ₖ bloch (tB j))) ≤ c * 2 ^ (-(l : ℤ)) := by sorry

end HarrowNielsenRobust
