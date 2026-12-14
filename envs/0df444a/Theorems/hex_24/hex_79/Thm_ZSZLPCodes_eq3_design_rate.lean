-- Prove2me | Theorems.hex_24.hex_79.Thm_ZSZLPCodes_eq3_design_rate
-- name    : ZSZLPCodes.eq3_design_rate
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:31.786762+00:00
-- url     : https://prove2.me/theorems/24792930-a3ae-5072-ada2-8c4586f56734
-- title:
--   Section 2.1, Eq. (3) — the five-block code has CSS condition (2) and design rate $1/5$
-- statement:
--   Let $\ell\ge0$ and let $A,B,C,D$ be $\ell\times\ell$ binary matrices, and let $H_X,H_Z$ be the five-block check matrices (1) on $n=5\ell$ qubits.
--
--   1. (eq. (2)) $H_XH_Z^{T}=0$ if and only if $[A,C^{T}]=[B,C^{T}]=[A,D^{T}]=[B,D^{T}]=0$, i.e. $A$ and $B$ commute with $C^{T}$ and with $D^{T}$.
--   2. (eq. (3)) If $H_XH_Z^{T}=0$, then $k=n-\mathrm{rank}\,H_X-\mathrm{rank}\,H_Z\ge\ell$, and for $\ell\ge1$, $k/n\ge1/5$.
--
--   Differences from the source:
--   - generalization: A, B, C, D binary with bounded row and column weights (LDPC) → arbitrary ℓ×ℓ binary matrices; reason: the rank bound behind (3) uses no weight bound; every LDPC instance is covered
--   - encoding: [X, Y] = XY + YX = 0 over F₂ → Commute X Y; reason: over F₂, XY + YX = 0 iff XY = YX
--   - encoding: k = n − rank H_X − rank H_Z, k/n ≥ 1/5 → cssDim in ℤ; (1/5 : ℚ) ≤ k/(5ℓ) for 0 < ℓ; reason: no truncated subtraction; k/n is undefined at n = 0
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Section 2.1, eqs. (2)–(3), pp. 9–10

import Mathlib
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_8b.hex_e1.Def_ZSZLPCodes_FiveBlock

open Matrix

namespace ZSZLPCodes

/-- arXiv:2607.27644v1, Section 2.1, eqs. (2)–(3) (pp. 9–10): for all `ℓ × ℓ` binary matrices
`A, B, C, D`, (i) the CSS condition `H_X H_Zᵀ = 0` of the five-block code (1) holds iff
`[A, Cᵀ] = [B, Cᵀ] = [A, Dᵀ] = [B, Dᵀ] = 0`; (ii) under it, `k = n − rank H_X − rank H_Z ≥ ℓ` on
`n = 5ℓ` qubits, and `k/n ≥ 1/5` when `ℓ ≥ 1`. -/
theorem eq3_design_rate (ℓ : ℕ) (A B C D : Matrix (Fin ℓ) (Fin ℓ) (ZMod 2)) :
    (fiveBlockHX A B C D * (fiveBlockHZ A B C D)ᵀ = 0 ↔
        Commute A Cᵀ ∧ Commute B Cᵀ ∧ Commute A Dᵀ ∧ Commute B Dᵀ) ∧
      (fiveBlockHX A B C D * (fiveBlockHZ A B C D)ᵀ = 0 →
        (ℓ : ℤ) ≤ cssDim (fiveBlockHX A B C D) (fiveBlockHZ A B C D) ∧
          (0 < ℓ → (1 / 5 : ℚ) ≤
            (cssDim (fiveBlockHX A B C D) (fiveBlockHZ A B C D) : ℚ) / (5 * ℓ : ℚ))) := by sorry

end ZSZLPCodes
