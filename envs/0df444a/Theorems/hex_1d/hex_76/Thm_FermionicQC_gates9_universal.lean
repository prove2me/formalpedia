-- Prove2me | Theorems.hex_1d.hex_76.Thm_FermionicQC_gates9_universal
-- name    : FermionicQC.gates9_universal
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:58:38.899507+00:00
-- url     : https://prove2.me/theorems/1d767d9e-e3e6-5743-948d-d03739223cf4
-- title:
--   Sec. 4, universality of gate set (9) (p. 6) — Universality of the parity-preserving gate set (9)
-- statement:
--   The qubit gates $\Lambda(e^{i\pi/4})$, $\Lambda(\sigma^z)$, $\tilde H:|a,b\rangle\mapsto2^{-1/2}\sum_c(-1)^{bc}|a+b+c,c\rangle$ of (9), applied to distinct qubits, are universal for parity-preserving operators: for every $m$, every parity-preserving unitary $U$ on $m$ qubits and every $\varepsilon>0$ there are $a$ ancilla qubits and a circuit $C$ on $m+a$ qubits with $\|C(\xi\otimes|0^a\rangle)-e^{i\theta}(U\xi)\otimes|0^a\rangle\|\le\varepsilon\|\xi\|$ for all $\xi$.
--
--   Differences from the source:
--   - reading: 'universal set' (pp. 4-8) → IsUniversalParity: every parity-preserving unitary on m LFMs, every ε > 0: some circuit of gate applications on m + a modes, ancillas |0⟩ padded on the right and returned to |0⟩, approximates U up to a global phase e^{iθ} within ε‖ξ‖ for all ξ; reason: the paper's notion (p. 4: 'to any given precision, using ancillas'; p. 5: gates up to overall phase factors; only parity-preserving operators are physical)
-- source:
--   arXiv:quant-ph/0003137v2, Sec. 4, universality of gate set (9) (p. 6)

import Mathlib
import Definitions.hex_38.hex_9c.Def_FermiCap_Gaussian_Majorana
import Definitions.hex_6e.hex_7c.Def_FermionicQC_Fock
import Definitions.hex_42.hex_bf.Def_FermionicQC_Gates
import Definitions.hex_84.hex_96.Def_FermionicQC_Tilde

/-!
Bravyi, Kitaev, *Fermionic quantum computation*, arXiv:quant-ph/0003137v2, Sec. 4, universality of gate set (9) (p. 6).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators

namespace FermionicQC

open FermiCap.Gaussian

attribute [local instance] Classical.propDecidable

/-- **Sec. 4, universality of the gate set (9)** (pp. 6-8). The qubit gates `Λ(e^{iπ/4})`, `Λ(σ^z)` and `H̃` represent
every parity-preserving unitary to any given precision, using ancillas, up to an overall phase. -/
theorem gates9_universal : IsUniversalParity (qubitApps gates9) := by sorry

end FermionicQC
