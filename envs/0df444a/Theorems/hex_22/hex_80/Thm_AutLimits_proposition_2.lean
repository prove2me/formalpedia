-- Prove2me | Theorems.hex_22.hex_80.Thm_AutLimits_proposition_2
-- name    : AutLimits.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:27:41.594923+00:00
-- url     : https://prove2.me/theorems/22802d06-8a52-56a2-84bb-387f6072661e
-- title:
--   Proposition 2 (p. 30) — Pauli phase correction for binary stabilizer automorphisms
-- statement:
--   **Proposition 2** (arXiv:2609.19250v1, p. 30). For every ⟦n,k⟧ stabilizer code with signed stabilizer group S and binary stabilizer space C ⊆ F2^{2n}, and every n-qubit Clifford W whose symplectic representation γ ∈ Sp(2n,F2) satisfies γC = C, there is an n-qubit Pauli P with (PW)S(PW)† = S; PW has symplectic representation γ and induces on C⊥/C the projective logical Clifford action determined by γ.
--
--   Conventions: binary symplectic model of Clifford-level logical groups ($\mathrm{PCl}_k\cong\mathrm{Sp}(2k,\mathbb F_2)$, $(x\,|\,z)$ order, $P(2k,\mathbb F_2)=P_z$, $U(2k,\mathbb F_2)=U_z$, $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}$); every code has $n\ge k\ge1$.
--
--   Differences from the source:
--   - encoding: physical qubits [n] → an arbitrary finite type Q with n = |Q|; witnesses on Fin n; reason: relabelling qubits changes no instance
--   - reading: PW induces on C⊥/C the projective logical Clifford action determined by γ → PW has symplectic representation γ, preserves the codespace, and γ maps C^⊥ onto itself (so [v] ↦ [γ v] is the induced action); reason: the logical action of a Clifford is read off its symplectic representation on C^⊥/C (Definition 26, Lemma 14)
--   - encoding: (PW) S (PW)† = S → every s ∈ S is (PW) s′ (PW)† for some s′ ∈ S and conversely; reason: set equality written elementwise
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Proposition 2, p. 30

import Mathlib
import Definitions.hex_82.hex_7a.Def_AutLimits_Unitary

set_option autoImplicit false

open Matrix Pointwise

namespace AutLimits

/-- **Proposition 2** (Pauli phase correction for binary stabilizer automorphisms;
arXiv:2609.19250v1, p. 30). Let `C` be an `⟦n, k⟧` stabilizer code with signed stabilizer group
`S` and binary stabilizer space `C`, and let `W` be a physical Clifford whose symplectic
representation `γ ∈ Sp(2n, F₂)` preserves `C`. Then some physical Pauli `P` has
`(PW) S (PW)† = S`; `PW` has the same symplectic representation `γ`, preserves the codespace, and
`γ` maps `C^⊥` onto itself, so that `PW` induces on `C^⊥/C` the logical action `[v] ↦ [γ v]`
determined by `γ`. -/
theorem proposition_2 {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : SignedStabCode Q k)
    (W : Op Q) (hW : W ∈ unitary (Op Q)) (γ : Sp Q) (hγ : HasSympRep W (toBMat γ))
    (hC : γ • (C.space : Set (BVec Q)) = C.space) :
    ∃ v : BVec Q,
      (∀ s : (Op Q)ˣ, s ∈ C.S ↔
        ∃ s' ∈ C.S, (s : Op Q) = (pauliOp v * W) * (s' : Op Q) * star (pauliOp v * W)) ∧
      HasSympRep (pauliOp v * W) (toBMat γ) ∧
      PreservesSpace (codespace C) (pauliOp v * W) ∧
      γ • (sympPerp C.space : Set (BVec Q)) = sympPerp C.space := by sorry

end AutLimits
