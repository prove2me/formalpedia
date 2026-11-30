-- Prove2me | Theorems.hex_0a.hex_73.Thm_LindbladTolerant_Testing_Aux_lindblad_evolution_channel
-- name    : LindbladTolerant.Testing.Aux.lindblad_evolution_channel
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:02:56.252241+00:00
-- url     : https://prove2.me/theorems/0a73a926-628a-578e-9f70-18e563789875
-- title:
--   Lindblad evolution $e^{t\mathcal L}$ is a quantum channel
-- statement:
--   Let $\mathcal L$ be an $n$-qubit Lindblad generator, $\mathcal L(X)=-i[H,X]+\sum_aL_aXL_a^\dagger-\tfrac12\{A,X\}$ with $H=H^\dagger$ and $A=\sum_aL_a^\dagger L_a$. For every $t\ge0$ the map $\mathcal E_t=e^{t\mathcal L}$ is completely positive and trace preserving:
--
--   $$(\mathcal E_t\otimes\mathrm{Id}_R)(X)\succeq0\ \text{ for all }X\succeq0,\qquad \operatorname{Tr}\mathcal E_t(X)=\operatorname{Tr}X.$$
--
--   This is the statement that the maps $\mathcal E_t$, $t\ge0$, form a one-parameter semigroup of quantum channels (Section 2.3), used for the oracle channels of the testing model.
--
--   **Formalization Note** Complete positivity is `IsCP` (positivity of $\mathcal E_t\otimes\mathrm{Id}$ on every finite ancilla) and $e^{t\mathcal L}$ is the matrix exponential of the superoperator matrix.
-- source:
--   Bao–Cai–Shang, Optimal Tolerant Testing of Lindbladian Dissipation, STOC 2027 #238, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/238.pdf, Section 2.3, p.12 (after Eq. (19)); [GKS76, Lin76]

import Definitions.hex_3e.hex_e8.Def_LindbladTolerant_Testing_matrix_model
import Definitions.hex_1e.hex_69.Def_LindbladTolerant_Testing_lindblad_model

set_option autoImplicit false
open scoped ComplexOrder Matrix BigOperators

namespace LindbladTolerant.Testing.Aux

theorem lindblad_evolution_channel {n : ℕ} (g : Super (Qubits n) (Qubits n))
    (hg : IsLindblad g) (t : ℝ) (ht : 0 ≤ t) :
    IsCP (evolution g t) ∧
      ∀ x : Op (Qubits n), (applySuper (evolution g t) x).trace = x.trace := by sorry

end LindbladTolerant.Testing.Aux
