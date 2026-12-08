-- Prove2me | Theorems.hex_47.hex_c4.Thm_CatalyticQEC_pauli_symplectic
-- name    : CatalyticQEC.pauli_symplectic
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:55:24.594143+00:00
-- url     : https://prove2.me/theorems/47c41b86-b9c8-5eb5-89a0-e4a6d84bbfbf
-- title:
--   Pauli–symplectic correspondence, Eqs. (1)-(2) (p. 5) — [N] is an isomorphism, independence, and N_u N_v = (−1)^{u⊙v} N_v N_u
-- statement:
--   For every $n$: (1) $[N_u][N_v]=[N_{u+v}]$ for all $u,v\in(\mathbb Z_2)^{2n}$; the induced map on phase classes is injective ($[N_u]=[N_v]\Rightarrow u=v$) and onto the classes of $n$-qubit Pauli matrices (every $A_1\otimes\cdots\otimes A_n$ with $A_i\in\{I,X,Y,Z\}$ equals some $N_u$), so $[N]:(\mathbb Z_2)^{2n}\to[\Pi^n]$ is an isomorphism; consequently, if $u_1,\dots,u_m$ are linearly independent, no $N_{u_j}$ equals, up to a phase, a product of the other $N_{u_i}$; (2) $N_uN_v=(-1)^{u\odot v^T}N_vN_u$.
--
--   Differences from the source:
--   - encoding: qubits 1..n, vectors u = (z|x) ∈ (Z2)^{2n}, operators on H^{⊗n} → qubits Fin n (0-based), u : (Fin n → ZMod 2) × (Fin n → ZMod 2) (Z-part first), operators as matrices indexed by basis labels Fin n → ZMod 2; reason: Lean convention; same objects
--   - generalization: no element [N_{u_j}] is a product of others → no N_{u_j} is, up to a phase, the product of any finite list of N_{u_i}, i ≠ j (any order, repetitions allowed); reason: covers the paper's products of distinct others (lists without repetition); phases absorb the order
-- source:
--   arXiv:quant-ph/0608027v2, Pauli–symplectic correspondence, Eqs. (1)-(2) (p. 5), p. 5

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic
import Definitions.hex_a1.hex_e0.Def_CatalyticQEC_Pauli

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Eqs. (1)-(2) (p. 5).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **Eqs. (1)-(2)** (p. 5). The map `[N] : (Z₂)^{2n} → [Πⁿ]` is an isomorphism: `[N_u][N_v] = [N_{u+v}]`,
`N` is injective on phase classes and every Pauli string `A₁ ⊗ ⋯ ⊗ A_n`, `A_i ∈ {I, X, Y, Z}`, is some
`N_u`; Pauli matrices with linearly independent labels are independent (none is, up to a phase, a product
of the others); and `N_u N_v = (-1)^{u ⊙ v^T} N_v N_u`. -/
theorem pauli_symplectic (n : ℕ) :
    (∀ u v : SympVec (Fin n), PhaseEq (pauliN u * pauliN v) (pauliN (u + v))) ∧
    (∀ u v : SympVec (Fin n), PhaseEq (pauliN u) (pauliN v) → u = v) ∧
    (∀ A : Fin n → Matrix (ZMod 2) (ZMod 2) ℂ,
      (∀ i, A i ∈ ({1, pauliX, pauliY, pauliZ} : Set (Matrix (ZMod 2) (ZMod 2) ℂ))) →
      ∃ u : SympVec (Fin n), pauliN u = fun a b => ∏ i, A i (a i) (b i)) ∧
    (∀ (m : ℕ) (w : Fin m → SympVec (Fin n)), LinearIndependent (ZMod 2) w →
      ∀ (j : Fin m) (l : List (Fin m)), (∀ i ∈ l, i ≠ j) →
        ¬ PhaseEq (pauliN (w j)) (l.map (fun i => pauliN (w i))).prod) ∧
    (∀ u v : SympVec (Fin n),
      pauliN u * pauliN v = ((-1 : ℂ) ^ (sp u v).val) • (pauliN v * pauliN u)) := by sorry

end CatalyticQEC
