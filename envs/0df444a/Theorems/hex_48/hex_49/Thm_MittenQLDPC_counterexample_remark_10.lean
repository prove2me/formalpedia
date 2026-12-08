-- Prove2me | Theorems.hex_48.hex_49.Thm_MittenQLDPC_counterexample_remark_10
-- name    : MittenQLDPC.counterexample_remark_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:12.614583+00:00
-- url     : https://prove2.me/theorems/48499140-f18d-5c60-8c32-1dd3179161f8
-- title:
--   Counterexample to Theorem 7 without full row rank (Remark 10) — a $[[200,13,10]]$ code with $d_A=d_B=8$
-- statement:
--   For $G=C_4\times C_2=\langle x,y\mid x^4=y^2=e,\ xy=yx\rangle$ and the base matrices $A,B\in\mathbb F_2[G]^{3\times4}$ of (G10): $\operatorname{rank}_{\mathbb F_2}L(A)=22$ and $\operatorname{rank}_{\mathbb F_2}R(B)=23$ (both $<24=r_1|G|=r_2|G|$), $d_A=d_B=8$, and $\mathrm{LP}(A,B)$ has $n=200$, $k=13$ and $d_Q=10$; so $d_Q=10>8=d_A=d_B$ (G11) and the conclusion of Theorem 7 fails without the full row rank condition.
--
--   Differences from the source:
--   - encoding: G = C₄ × C₂ = ⟨x, y | x⁴ = y² = e, xy = yx⟩ → Multiplicative (ZMod 4) × Multiplicative (ZMod 2), x = (ofAdd 1, 1), y = (1, ofAdd 1); reason: the same group with the same generators
--   - encoding: distances d_A, d_B (G1), d_x, d_z, d_Q (G2) as minima → ℕ∞-valued infima (published ZSZLPCodes.codeDistance, xDistance, zDistance, cssDistance) with min ∅ = ⊤; reason: Lean convention; equal to the paper's minimum whenever the set is nonempty, and no junk value 0
--   - encoding: k = n − rank H_X − rank H_Z (A25) → cssDim / lpK computed in ℤ; reason: avoids truncated subtraction; same value
-- source:
--   arXiv:2607.28795v2, Counterexample to Theorem 7 without full row rank (Remark 10, Eqs. (G10)-(G11)), p. 63

import Mathlib
import Definitions.hex_59.hex_f4.Def_MittenQLDPC_Counterexample

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Counterexample to Theorem 7 without full row rank** (arXiv:2607.28795v2, Remark 10,
(G10)-(G11), p. 63). For `G = C₄ × C₂` and the base matrices `A, B ∈ R^{3×4}` of (G10):
`rank_{F₂} L(A) = 22` and `rank_{F₂} R(B) = 23` (both `< r₁|G| = r₂|G| = 24`), `d_A = d_B = 8`
(G1), and `LP(A, B)` is a `[[200, 13, 10]]` code: `n = 200`, `k = 13`, `d_Q = 10`. Hence
`d_Q = 10 > 8 = d_A = d_B` (G11). -/
theorem counterexample_remark_10 :
    (matL ceA).rank = 22 ∧ (matR ceB).rank = 23 ∧ dL ceA = 8 ∧ dR ceB = 8 ∧
    Fintype.card (LPQubit (Fin 3) (Fin 4) (Fin 3) (Fin 4) C4C2) = 200 ∧
    lpK ceA ceB = 13 ∧ lpD ceA ceB = 10 := by sorry

end MittenQLDPC
