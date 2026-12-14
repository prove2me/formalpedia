-- Prove2me | Theorems.hex_0d.hex_bd.Thm_MittenQLDPC_theorem_8
-- name    : MittenQLDPC.theorem_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:48.537835+00:00
-- url     : https://prove2.me/theorems/0dbd7a76-1f6a-5bbe-be46-f5f9f63e90bd
-- title:
--   Theorem 8 — element-order bound: an entry $1+g$ forces $d_{A_L}\le\operatorname{ord}(g)$ and $d_Q\le\operatorname{ord}(g)$
-- statement:
--   Let $A\in\mathbb F_2[G]^{1\times n_a}$ have an entry equal to $1+g$ for some $g\in G$. Then $\ker L(A)$ contains a nonzero codeword of Hamming weight $\operatorname{ord}(g)$, so the classical distance is at most $\operatorname{ord}(g)$; and, by Theorem 7, for every $B\in\mathbb F_2[G]^{r_2\times c_2}$ with $1<n_a$, $r_2<c_2$ and $L(A)$, $R(B)$ of full row rank, $d_Q(\mathrm{LP}(A,B))\le\operatorname{ord}(g)$.
--
--   Differences from the source:
--   - reading: "by Theorem 7, the quantum code LP(A,B) then satisfies d_Q ≤ ord(g)" (B unspecified) → the quantum clause for every B to which Theorem 7 applies: 1 < n_a, r₂ < c₂, L(A) and R(B) of full row rank; reason: the clause is derived from Theorem 7, which needs these hypotheses (the Remark 10 counterexample shows they cannot be dropped in general); the classical clause carries no extra hypothesis
--   - encoding: distances d_A, d_B (G1), d_x, d_z, d_Q (G2) as minima → ℕ∞-valued infima (published ZSZLPCodes.codeDistance, xDistance, zDistance, cssDistance) with min ∅ = ⊤; reason: Lean convention; equal to the paper's minimum whenever the set is nonempty, and no junk value 0
-- source:
--   arXiv:2607.28795v2, Theorem 8, p. 65

import Mathlib
import Definitions.hex_10.hex_72.Def_MittenQLDPC_GroupBounds

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Theorem 8** (Element-order bound, arXiv:2607.28795v2, p. 65). Let `A ∈ R^{1×n_a}` have an
entry equal to `1 + g` for some `g ∈ G`. Then `ker L(A)` contains a nonzero codeword of Hamming
weight `ord(g)`, so the classical distance is at most `ord(g)`; and, by Theorem 7, for every
`B ∈ R^{r₂×c₂}` to which Theorem 7 applies (`1 < n_a`, `r₂ < c₂`, `L(A)` and `R(B)` of full row
rank), the quantum code satisfies `d_Q(LP(A, B)) ≤ ord(g)`. -/
theorem theorem_8 {G : Type*} [Group G] [Fintype G] [DecidableEq G] {nₐ : ℕ} (A : Matrix (Fin 1) (Fin nₐ) (GA G)) (j : Fin nₐ) (g : G)
    (hA : A 0 j = 1 + gOf g) :
    (∃ u : Fin nₐ × G → ZMod 2, u ≠ 0 ∧ matL A *ᵥ u = 0 ∧ hammingNorm u = orderOf g) ∧
    dL A ≤ (orderOf g : ℕ∞) ∧
    ∀ {r₂ c₂ : ℕ} (B : Matrix (Fin r₂) (Fin c₂) (GA G)), 1 < nₐ → r₂ < c₂ →
      FullRowRank (matL A) → FullRowRank (matR B) → lpD A B ≤ (orderOf g : ℕ∞) := by sorry

end MittenQLDPC
