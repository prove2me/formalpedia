-- Prove2me | Theorems.hex_0a.hex_79.Thm_ZSZLPCodes_eq14_full_rank
-- name    : ZSZLPCodes.eq14_full_rank
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:07.412701+00:00
-- url     : https://prove2.me/theorems/0a79dfed-a88d-59da-8008-221ad748a54d
-- title:
--   Section 2.4, Eq. (14) — full-rank seed codes give $\mathrm{rank}\,H_X=\mathrm{rank}\,H_Z=2\ell$ and $k=\ell=k_{\mathrm{left}}=k_{\mathrm{right}}$
-- statement:
--   Let $G$ be a finite group of order $\ell$, $a,b,c,d\in\mathbb F_2[G]$, and let $H_X,H_Z$ be the five-block code (1) with $A=L[a]$, $B=L[b]$, $C=R[c]$, $D=R[d]$. If $H_{\mathrm{left}}=(L[a]\ L[b])$ and $H_{\mathrm{right}}=(R[c]\ R[d])$ have full row rank $\ell$, then
--   $$\mathrm{rank}\,H_X=2\,\mathrm{rank}\,H_{\mathrm{left}}=2\ell,\qquad\mathrm{rank}\,H_Z=2\,\mathrm{rank}\,H_{\mathrm{right}}=2\ell,$$
--   and $k=5\ell-\mathrm{rank}\,H_X-\mathrm{rank}\,H_Z=\ell=k_{\mathrm{left}}=k_{\mathrm{right}}$, where $k_{\mathrm{left}}=2\ell-\mathrm{rank}\,H_{\mathrm{left}}$ and $k_{\mathrm{right}}=2\ell-\mathrm{rank}\,H_{\mathrm{right}}$.
--
--   Differences from the source:
--   - generalization: G a ZSZ group → every finite group G; reason: the argument uses only the block structure of (12) and row counts; ZSZ groups are a special case
--   - encoding: full rank; k, k_left, k_right → rank = |G| (full row rank); cssDim and classicalDim in ℤ; reason: Lean convention; same instances
-- source:
--   Yifan Hong, Quantum LDPC codes with design rate 1/5 and good performance below 1000 physical qubits, arXiv:2607.27644v1, Section 2.4, eq. (14), pp. 14–15

import Mathlib
import Definitions.hex_21.hex_25.Def_ZSZLPCodes_GroupAlgebra
import Definitions.hex_74.hex_2d.Def_ZSZLPCodes_BinaryCodes
import Definitions.hex_58.hex_73.Def_ZSZLPCodes_TwoBlock
import Definitions.hex_2c.hex_1d.Def_ZSZLPCodes_LPCode

open Matrix

namespace ZSZLPCodes

/-- arXiv:2607.27644v1, Section 2.4, eq. (14) (pp. 14–15), for every finite group `G`: if
`H_left = (L[a] L[b])` and `H_right = (R[c] R[d])` have full row rank `ℓ = |G|`, then
`rank H_X = 2 rank H_left = 2ℓ`, `rank H_Z = 2 rank H_right = 2ℓ` for the code (1) with
`A = L[a], B = L[b], C = R[c], D = R[d]`, and `k = n − rank H_X − rank H_Z = ℓ = k_left = k_right`. -/
theorem eq14_full_rank {G : Type*} [Group G] [Fintype G] (a b c d : GA G)
    (hl : (Hleft a b).rank = Fintype.card G) (hr : (Hright c d).rank = Fintype.card G) :
    (lpHX a b c d).rank = 2 * (Hleft a b).rank ∧
      (lpHX a b c d).rank = 2 * Fintype.card G ∧
      (lpHZ a b c d).rank = 2 * (Hright c d).rank ∧
      (lpHZ a b c d).rank = 2 * Fintype.card G ∧
      cssDim (lpHX a b c d) (lpHZ a b c d) = Fintype.card G ∧
      cssDim (lpHX a b c d) (lpHZ a b c d) = classicalDim (Hleft a b) ∧
      cssDim (lpHX a b c d) (lpHZ a b c d) = classicalDim (Hright c d) := by sorry

end ZSZLPCodes
