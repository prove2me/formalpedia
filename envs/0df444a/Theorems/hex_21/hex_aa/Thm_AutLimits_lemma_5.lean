-- Prove2me | Theorems.hex_21.hex_aa.Thm_AutLimits_lemma_5
-- name    : AutLimits.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:28:24.535619+00:00
-- url     : https://prove2.me/theorems/21aab8a6-ee2e-534c-a343-88e6e31dae4b
-- title:
--   Lemma 5 (p. 44) — Separation of diagonal physical gates from qubit permutations
-- statement:
--   **Lemma 5** (arXiv:2609.19250v1, p. 44). For every ⟦n,k⟧ CSS code, π ∈ S_n and single-qubit diagonal unitaries D_1..D_n: if Uπ(⊗_i D_i) preserves the codespace, then Uπ and ⊗_i D_i each preserve the codespace.
--
--   Conventions: binary symplectic model of Clifford-level logical groups ($\mathrm{PCl}_k\cong\mathrm{Sp}(2k,\mathbb F_2)$, $(x\,|\,z)$ order, $P(2k,\mathbb F_2)=P_z$, $U(2k,\mathbb F_2)=U_z$, $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}$); every code has $n\ge k\ge1$.
--
--   Differences from the source:
--   - encoding: physical qubits [n] → an arbitrary finite type Q with n = |Q|; witnesses on Fin n; reason: relabelling qubits changes no instance
--   - reading: an ⟦n,k⟧ CSS code (codespace) → the CSS code with stabilizers X^a Z^b, (a|b) ∈ C_x ⊕ C_z, all of sign +1 (cssCodespace); reason: the proof uses the coset-state basis (B38), which is the codespace of the all-plus CSS code; with arbitrary signs the claim fails (e.g. stabilizers X₁, −X₂: U_{(12)}(Z⊗Z⊗I) preserves the codespace, U_{(12)} does not)
--   - encoding: "valid logical gate" → the operator maps the codespace into itself (PreservesSpace); reason: a unitary mapping a finite-dimensional subspace into itself maps it onto itself
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Lemma 5, p. 44

import Mathlib
import Definitions.hex_82.hex_7a.Def_AutLimits_Unitary

set_option autoImplicit false

open Matrix Pointwise

namespace AutLimits

/-- **Lemma 5** (separation of diagonal physical gates from qubit permutations;
arXiv:2609.19250v1, p. 44). Let `C` be an `⟦n, k⟧` CSS code (stabilizers `X^a`, `Z^b`, `a ∈ C_x`,
`b ∈ C_z`). If `U = U_π (⊗ᵢ Dᵢ)` with `π ∈ S_n` and single-qubit diagonal unitaries `Dᵢ`
preserves the codespace, then `U_π` and `⊗ᵢ Dᵢ` each preserve the codespace. -/
theorem lemma_5 {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : CSSCode Q k)
    (π : Equiv.Perm Q) (D : Q → Op1) (hDu : ∀ i, D i ∈ unitary Op1) (hDd : ∀ i, (D i).IsDiag)
    (hU : PreservesSpace (cssCodespace C) (permOp π * tensorOp D)) :
    PreservesSpace (cssCodespace C) (permOp π) ∧ PreservesSpace (cssCodespace C) (tensorOp D) := by sorry

end AutLimits
