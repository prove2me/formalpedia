-- Prove2me | Theorems.hex_2b.hex_04.Thm_HarrowNielsenRobust_eq_35
-- name    : HarrowNielsenRobust.eq_35
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:08:09.868962+00:00
-- url     : https://prove2.me/theorems/2b0409d0-6f0f-5357-9bc8-f93a47030fce
-- title:
--   Eq. (35) (with Eq. (36)) — $D(p_x,\tilde p_x)\le cp(n)2^{-l}$, and $\le\epsilon$ for $l=\lceil\log_2(cp(n)/\epsilon)\rceil$
-- statement:
--   In the setting of Proposition 2, measure the qubits in a subset $S$ in the computational basis: $p_x(y)$ is the outcome distribution of the final state $\sigma_P$, and $\tilde p_x(y)$ the simulated one (qubit $k\in S$ reads 0 with probability $(1+s_k^3)/2$, under the final distribution $\tilde p_P$). Then $D(p_x,\tilde p_x)\le cP2^{-l}$ (Eq. (35)), and for every $\epsilon>0$, choosing $l=\lceil\log_2(cP/\epsilon)\rceil$ gives $D(p_x,\tilde p_x)\le\epsilon$ (Eq. (36)).
--
--   Differences from the source:
--   - encoding: l ≡ ⌈log₂(c p(n)/ε)⌉ → l = ⌈logb 2 (max 1 (c P/ε))⌉₊ (a natural number); reason: l must be a natural number; when c P ≤ ε the printed value is ≤ 0 and l = 0 already gives c P 2^{-l} ≤ ε
--   - generalization: the gate simulation procedure of p. 5 → any kernels meeting the Eq. (20) guarantee; reason: as in Lemma 1
--   - encoding: a uniform circuit family with p(n) gates → one circuit with P gates; reason: as in Proposition 2
-- source:
--   arXiv:quant-ph/0301108v1, Eq. (35), p. 6

import Mathlib
import Definitions.hex_de.hex_d9.Def_HarrowNielsenRobust_Basic
import Definitions.hex_a6.hex_a4.Def_HarrowNielsenRobust_Simulation

set_option autoImplicit false

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

/-- Eqs. (35)–(36), arXiv:quant-ph/0301108v1, p. 6. In the setting of Proposition 2, for a measurement
of the qubits in `S` in the computational basis, the actual output distribution `p_x(y)` of the
final state and the simulated distribution `p̃_x(y)` satisfy `D(p_x, p̃_x) ≤ c P 2^{-l}`; and for
every `ε > 0`, the choice `l = ⌈log₂(c P/ε)⌉` (taken as `0` when `c P ≤ ε`) gives
`D(p_x, p̃_x) ≤ ε`. -/
theorem eq_35 {q : ℕ} (c : ℝ) (l P : ℕ) (x : Fin q → Fin 2) (a b : ℕ → Fin q)
    (E : ℕ → MatrixMap (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (K : ℕ → Config q → Config q →₀ ℝ)
    (hab : ∀ m < P, a m ≠ b m) (hE : ∀ m < P, IsChannel (E m) ∧ IsSeparableOp (E m))
    (hK : ∀ m < P, SimulatesGate c l (a m) (b m) (E m) (K m)) (S : Finset (Fin q)) :
    l1Dist (measDist S (trueState x a b E P)) (simMeasDist S (simDist x K P)) ≤
        c * P * 2 ^ (-(l : ℤ)) ∧
      ∀ ε : ℝ, 0 < ε → l = ⌈Real.logb 2 (max 1 (c * P / ε))⌉₊ →
        l1Dist (measDist S (trueState x a b E P)) (simMeasDist S (simDist x K P)) ≤ ε := by sorry

end HarrowNielsenRobust
