-- Prove2me | Theorems.hex_31.hex_a9.Thm_GongMSD_theorem_3_6
-- name    : GongMSD.theorem_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:12.504054+00:00
-- url     : https://prove2.me/theorems/31a9761f-1d6f-50ec-b414-c3bc91c608d6
-- title:
--   Theorem 3.6 — $(-1)^{\mathrm{tr}_{\mathbb F_{2^{\ell_n}}/\mathbb F_2}(c_n\gamma^n)}$ is in exactly level $\mathrm{wt}(n)$, or trivial if $c_n=0$
-- statement:
--   Let $s\ge1$, $q=2^s$, $0\le n<q-1$, $\ell_n$ the size of the 2-cyclotomic coset of $n$ (Eq. (22)), $c_n\in\mathbb F_{2^{\ell_n}}$ and $B$ any $\mathbb F_2$-basis of $\mathbb F_q$. The single-qudit gate $|\gamma\rangle\mapsto(-1)^{\mathrm{tr}_{\mathbb F_{2^{\ell_n}}/\mathbb F_2}(c_n\gamma^n)}|\gamma\rangle$ (expanded through $B$) is in exactly the $\mathrm{wt}(n)$-th level of the Clifford hierarchy if $c_n\ne0$; if $c_n=0$ it is a scalar (trivial up to a global phase).
--
--   Differences from the source:
--   - encoding: $n=0$, $c_0\ne0$: "exactly the $0$-th level" → $\mathcal C_0=U(1)\cdot I$; the gate is $-I$; reason: boundary convention ($\mathrm{wt}(0)=0$, $\ell_0=1$)
--   - encoding: $c_n\in\mathbb F_{2^{\ell_n}}$ and its trace → $c_n^{2^{\ell_n}}=c_n$ and $\sum_{j<\ell_n}x^{2^j}$ in $\mathbb F_q$; reason: same values
--   - encoding: the qudit gate → its qubit expansion in every basis $B$; reason: footnote 10: the level does not depend on $B$
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Theorem 3.6, p. 19

import Mathlib
import Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-- **Theorem 3.6** (arXiv:2608.09727v1, p. 19). For `q = 2^s`, `0 ≤ n < q - 1`, `ℓ_n = |C_n|` and
`c_n ∈ F_{2^{ℓ_n}}`, the gate `|γ⟩ ↦ (-1)^{tr_{F_{2^{ℓ_n}}/F_2}(c_n γ^n)}|γ⟩` (expanded in any basis
`B`) is in exactly the `wt(n)`-th level if `c_n ≠ 0`, and is a scalar (trivial up to a global
phase) if `c_n = 0`. -/
theorem theorem_3_6 (s : ℕ) (hs : 1 ≤ s) (n : ℕ) (hn : n < 2 ^ s - 1) (c : BinField s)
    (hc : c ^ (2 ^ cosetSize s n) = c) (B : Module.Basis (Fin s) (ZMod 2) (BinField s)) :
    (c ≠ 0 → InExactLevel (quditSignGate B fun γ => toBit (trL (cosetSize s n) (c * γ ^ n)))
        (binWt n)) ∧
      (c = 0 → quditSignGate B (fun γ => toBit (trL (cosetSize s n) (c * γ ^ n))) ∈
        scalarOps (Fin s)) := by sorry

end GongMSD
