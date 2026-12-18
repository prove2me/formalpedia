-- Prove2me | Theorems.hex_04.hex_3e.Thm_MittenQLDPC_theorem_7
-- name    : MittenQLDPC.theorem_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:41:35.777487+00:00
-- url     : https://prove2.me/theorems/043e2e72-129f-5d03-b509-a679ef4a0c01
-- title:
--   Theorem 7 — classical base-code distances upper-bound the LP code distance under full row rank
-- statement:
--   Let $G$ be a finite group, $A\in\mathbb F_2[G]^{r_1\times c_1}$ and $B\in\mathbb F_2[G]^{r_2\times c_2}$ with $r_1<c_1$, $r_2<c_2$, and $L(A)$, $R(B)$ of full row rank. With $d_A=\min\{\operatorname{wt}u:0\ne u\in\ker L(A)\}$, $d_B=\min\{\operatorname{wt}v:0\ne v\in\ker R(B)\}$ (G1) and, for $\mathrm{LP}(A,B)$, $d_x=\min\{\operatorname{wt}x:x\in\ker H_Z\setminus\operatorname{rowspace}H_X\}$, $d_z=\min\{\operatorname{wt}z:z\in\ker H_X\setminus\operatorname{rowspace}H_Z\}$ (G2), $d_Q=\min(d_x,d_z)$: $d_x\le d_B$, $d_z\le d_A$ (G3), and $d_Q\le\min(d_A,d_B)$ (G4).
--
--   Differences from the source:
--   - encoding: matrices over R = F2[G] of size r×c; Kronecker products over R with the row-major vec of (A27); qubit vectors (b(vec V), b(vec U)) → Matrix (Fin r) (Fin c) (GA G); Matrix.kronecker on product index types (lexicographic = row-major); qubits ((Fin c₁ × Fin c₂) × G) ⊕ ((Fin r₁ × Fin r₂) × G); reason: relabelling of coordinates; the same check matrices entry for entry
--   - encoding: distances d_A, d_B (G1), d_x, d_z, d_Q (G2) as minima → ℕ∞-valued infima (published ZSZLPCodes.codeDistance, xDistance, zDistance, cssDistance) with min ∅ = ⊤; reason: Lean convention; equal to the paper's minimum whenever the set is nonempty, and no junk value 0
-- source:
--   arXiv:2607.28795v2, Theorem 7, p. 59

import Mathlib
import Definitions.hex_a4.hex_fa.Def_MittenQLDPC_LiftedProduct

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

namespace MittenQLDPC

open ZSZLPCodes

/-- **Theorem 7** (Classical distance upper bound of quantum distance, arXiv:2607.28795v2, pp. 59-60).
Let `R = F₂[G]` for a finite group `G`, `A ∈ R^{r₁×c₁}`, `B ∈ R^{r₂×c₂}` with `r₁ < c₁` and
`r₂ < c₂`, and assume the binary matrices `L(A)` and `R(B)` have full row rank. With
`d_A = min{wt u : 0 ≠ u ∈ ker L(A)}`, `d_B = min{wt v : 0 ≠ v ∈ ker R(B)}` (G1) and, for `LP(A, B)`,
`d_x = min{wt x : x ∈ ker H_Z ∖ rowspace H_X}`, `d_z = min{wt z : z ∈ ker H_X ∖ rowspace H_Z}` (G2),
`d_Q = min(d_x, d_z)`: `d_x ≤ d_B`, `d_z ≤ d_A` (G3), and hence `d_Q ≤ min(d_A, d_B)` (G4). -/
theorem theorem_7 {G : Type*} [Group G] [Fintype G] [DecidableEq G] {r₁ c₁ r₂ c₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin c₁) (GA G)) (B : Matrix (Fin r₂) (Fin c₂) (GA G))
    (hr₁ : r₁ < c₁) (hr₂ : r₂ < c₂) (hA : FullRowRank (matL A)) (hB : FullRowRank (matR B)) :
    lpDX A B ≤ dR B ∧ lpDZ A B ≤ dL A ∧ lpD A B ≤ min (dL A) (dR B) := by sorry

end MittenQLDPC
