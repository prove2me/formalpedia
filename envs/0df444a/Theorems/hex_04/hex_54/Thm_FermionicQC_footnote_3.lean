-- Prove2me | Theorems.hex_04.hex_54.Thm_FermionicQC_footnote_3
-- name    : FermionicQC.footnote_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:25.67492+00:00
-- url     : https://prove2.me/theorems/04542a6c-3506-5453-83fd-e5f5d3aa61eb
-- title:
--   Sec. 4, footnote 3 (p. 7) — Footnote 3: Λ(X) is exactly representable in the basis A for each X ∈ A
-- statement:
--   For each gate $X$ of the basis $A=\{\Lambda(e^{i\pi/4}),\Lambda(\sigma^z),H\}$ there is a circuit $C$ of qubit applications of gates of $A$ on the $1+p$ qubits of $\Lambda(X)$ ($p$ the arity of $X$) and $a$ ancilla qubits such that $C(|\psi\rangle\otimes|0\dots0\rangle)=(\Lambda(X)|\psi\rangle)\otimes|0\dots0\rangle$ for every $\psi$: an exact representation, with no phase. Consequently there is one constant $c$ such that every circuit of $s$ applications of gates of $A$ on $n$ qubits, $L_s\cdots L_1$, has $\Lambda(L_s\cdots L_1)$ represented exactly (with ancillas) by a circuit of at most $cs$ applications of gates of $A$.
--
--   Differences from the source:
--   - reading: 'Λ(X) can be represented by a circuit in the same basis exactly' → exact representation using ancilla qubits in |0⟩ returned to |0⟩; reason: the computation model of p. 4 allows ancillas; without ancillas the claim fails for X = Λ(e^{iπ/4}): every 3-qubit circuit over A has determinant ±1, while det Λ(Λ(e^{iπ/4})) = e^{iπ/4}
--   - encoding: 'the circuit for Λ(X) will be larger than the circuit for X only by a constant factor' → ∃ c, ∀ circuits L over A, Λ(∏L) is represented exactly by a circuit over A of length ≤ c·|L|; reason: 'a constant factor' is a constant independent of the circuit
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 4, footnote 3 (p. 7)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 4, footnote 3 (p. 7).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 4, footnote 3** (p. 7). For each gate `X` of the basis `A = {Λ(e^{iπ/4}), Λ(σ^z), H}`, the operator
`Λ(X)` is represented exactly (no phase) by a circuit in the same basis, using ancilla qubits in `|0⟩` that return
to `|0⟩`. Therefore (same footnote) a circuit of size `s` in `A` for `X` yields a circuit for `Λ(X)` of size at
most `c·s` in `A`, for one constant `c`. -/
theorem footnote_3 :
    (∀ g ∈ basisA, ∃ a : ℕ, ∃ C ∈ Submonoid.closure (qubitApps basisA (g.1 + 1 + a)),
      ∀ ψ : Qubits (g.1 + 1) → ℂ, C *ᵥ padAnc a ψ = padAnc a (ctrl g.2 *ᵥ ψ)) ∧
    ∃ c : ℕ, ∀ (n : ℕ) (L : List (Op n)), (∀ g ∈ L, g ∈ qubitApps basisA n) →
      ∃ a : ℕ, ∃ L' : List (Op (n + 1 + a)), (∀ g ∈ L', g ∈ qubitApps basisA (n + 1 + a)) ∧
        L'.length ≤ c * L.length ∧
        ∀ ψ : Qubits (n + 1) → ℂ, L'.prod *ᵥ padAnc a ψ = padAnc a (ctrl L.prod *ᵥ ψ) := by sorry

end FermionicQC
