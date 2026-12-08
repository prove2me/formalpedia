-- Prove2me | Theorems.hex_35.hex_b5.Thm_HarrowNielsenRobust_proposition_2
-- name    : HarrowNielsenRobust.proposition_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:07.588491+00:00
-- url     : https://prove2.me/theorems/35b536c9-d00e-5888-8009-7b6d2a654815
-- title:
--   Proposition 2 — $D(\sigma_m,\tilde\sigma_m)\le cm2^{-l}$
-- statement:
--   For a circuit of $P$ separable two-qubit gates $\mathcal E_1,\dots,\mathcal E_P$ (gate $\mathcal E_{m+1}$ acting on qubits $a_m\ne b_m$ of $q$ qubits; single-qubit gates count as two-qubit gates acting trivially on one qubit) applied to the basis state $|x\rangle$, simulated by gate-simulation procedures meeting Eq. (20) with constant $c$ and precision $l$, the true states $\sigma_m$ and the simulated states $\tilde\sigma_m=\sum_{\vec s}\tilde p_m(\vec s)\rho(\vec s)$ satisfy $D(\sigma_m,\tilde\sigma_m)\le cm2^{-l}$ for $m=0,\dots,P$.
--
--   Differences from the source:
--   - generalization: the gate simulation procedure of p. 5 → any kernels K_m meeting the Eq. (20) guarantee (SimulatesGate); reason: as in Lemma 1; the paper's procedure is such a kernel
--   - encoding: a uniform circuit family C_n with p(n) gates on q(n) qubits → one circuit: ℕ-indexed gates, qubit pairs and kernels, constrained for m < P; reason: the proposition is about one circuit; uniformity and polynomial sizes are not used
-- source:
--   arXiv:quant-ph/0301108v1, Proposition 2, p. 6

import Mathlib
import Definitions.hex_de.hex_d9.Def_HarrowNielsenRobust_Basic
import Definitions.hex_a6.hex_a4.Def_HarrowNielsenRobust_Simulation

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Proposition 2, arXiv:quant-ph/0301108v1, p. 6. For a circuit of `P` separable two-qubit gates
(the `(m+1)`-st gate `E m` acting on qubits `a m ≠ b m` of `q` qubits) on the initial basis state
`|x⟩`, simulated by procedures meeting Eq. (20), the true states `σ_m` and the simulated states
`σ̃_m = ∑_s p̃_m(s) ρ(s)` satisfy `D(σ_m, σ̃_m) ≤ c m 2^{-l}` for `m = 0, …, P`. -/
theorem proposition_2 {q : ℕ} (c : ℝ) (l P : ℕ) (x : Fin q → Fin 2) (a b : ℕ → Fin q)
    (E : ℕ → MatrixMap (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (K : ℕ → Config q → Config q →₀ ℝ)
    (hab : ∀ m < P, a m ≠ b m) (hE : ∀ m < P, IsChannel (E m) ∧ IsSeparableOp (E m))
    (hK : ∀ m < P, SimulatesGate c l (a m) (b m) (E m) (K m)) :
    ∀ m ≤ P, traceDist (trueState x a b E m) (simState x K m) ≤ c * m * 2 ^ (-(l : ℤ)) := by sorry

end HarrowNielsenRobust
