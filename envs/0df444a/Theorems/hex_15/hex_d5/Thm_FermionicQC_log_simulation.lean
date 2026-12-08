-- Prove2me | Theorems.hex_15.hex_d5.Thm_FermionicQC_log_simulation
-- name    : FermionicQC.log_simulation
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:15.833851+00:00
-- url     : https://prove2.me/theorems/15d53d05-371d-591d-a670-8f92ef755b14
-- title:
--   Sec. 5, O(log m) simulation of LFM gates (p. 8) — O(log m) simulation of LFM gates in the Bravyi–Kitaev encoding
-- statement:
--   The encoding $J$ of (19) maps basis vectors to basis vectors bijectively (it is onto). For all $m$, $p$, distinct LFMs $j_0,\dots,j_{p-1}<m$ and every parity-preserving operator $X$ on $p$ LFMs there are two lists $L_1,L_2$ of gates $\mathrm{CNOT}[a,b]$, $\mathrm{CZ}[a,b]$ ($a\ne b$) on $p+m$ qubits ($p$ ancillas first, then the $m$ code qubits), of total length at most $2p(3\lceil\log_2m\rceil+2)$, such that $C=L_2\,(X\otimes I)\,L_1$ satisfies $C(|0^p\rangle\otimes J|\xi\rangle)=|0^p\rangle\otimes J\,X\{j_0,\dots,j_{p-1}\}|\xi\rangle$ for every $\xi$: one application of $X$ and $O(\log m)$ qubit gates per fermionic gate.
--
--   Differences from the source:
--   - generalization: 'each LFM gate can be simulated by O(log m) qubit gates' → one application of X plus at most 2p(3⌈log₂ m⌉ + 2) CNOT/CZ gates; reason: explicit constant from (22) applied p times and undone; implies O(log m) for fixed p
--   - generalization: two extracted LFMs ('or some other number') → every number p of LFMs; reason: the p = 2 case is the source's; the recipe of p. 9 is the same for every p
--   - generalization: X a fermionic gate (unitary) → X any parity-preserving linear operator; reason: (18) and the circuit identity are linear in X; unitary gates are a special case
--   - encoding: extracted qubits at positions −p, …, −1 → p ancilla qubits in front of the code qubits, starting and ending in |0⟩; reason: indexing; 'represents' (Eq. (16)) is the stated identity on |0^p⟩ ⊗ J ξ
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 5, O(log m) simulation of LFM gates (p. 8)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde
import Definitions.hex_d4.hex_7e.Def_FermionicQC_Encodings

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 5, O(log m) simulation of LFM gates (p. 8).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 5, `O(log m)` simulation of LFM gates** (pp. 8-11; goal). The Bravyi–Kitaev encoding `J` of Eq. (19)
permutes the computational basis, and every application `X{j_0, …, j_{p-1}}` of a parity-preserving `p`-LFM operator
`X` to distinct LFMs of `m` LFMs is represented by a qubit circuit on `p` ancilla qubits (in front, starting and
ending in `|0⟩`) and the `m` code qubits, made of one application of `X` to the ancillas and at most
`2p(3⌈log₂ m⌉ + 2)` gates `CNOT[a,b]`, `CZ[a,b]`:
`C (|0…0⟩ ⊗ J|ξ⟩) = |0…0⟩ ⊗ J X{j_0, …, j_{p-1}} |ξ⟩` for every `|ξ⟩`. -/
theorem log_simulation (m p : ℕ) (j : Fin p → Fin m) (hj : Function.Injective j) (X : Op p)
    (hX : IsParityPreserving X) :
    Function.Bijective (bkCode m) ∧
    ∃ L₁ L₂ : List (Op (p + m)), (∀ g ∈ L₁ ++ L₂, IsCnotCz g) ∧
      (L₁ ++ L₂).length ≤ 2 * p * (3 * Nat.clog 2 m + 2) ∧
      ∀ ξ : Qubits m → ℂ,
        (L₂.prod * qubitApply X (Fin.castAdd m : Fin p → Fin (p + m)) * L₁.prod) *ᵥ
            zerosFront p (bkEncode m *ᵥ ξ) =
          zerosFront p (bkEncode m *ᵥ (lfmApply X j *ᵥ ξ)) := by sorry

end FermionicQC
