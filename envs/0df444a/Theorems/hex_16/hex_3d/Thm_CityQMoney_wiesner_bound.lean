-- Prove2me | Theorems.hex_16.hex_3d.Thm_CityQMoney_wiesner_bound
-- name    : CityQMoney.wiesner_bound
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:29:54.231238+00:00
-- url     : https://prove2.me/theorems/163d0546-da2e-5766-ac96-2e0d37d14189
-- title:
--   Counterfeiting Wiesner's quantum money succeeds with probability at most $(3/4)^n$
-- statement:
--   In Wiesner's quantum money on $n$ qubits the key is $(\theta,x)\in\{0,1\}^n\times\{0,1\}^n$ and the banknote is $|\psi_{\theta,x}\rangle=\bigotimes_i H^{\theta_i}|x_i\rangle$. A counterfeiter is an arbitrary quantum channel $\Phi$ from $n$ qubits to $2n$ qubits (given by a Stinespring isometry with any finite environment). Its success probability is
--   $$\operatorname{wiesnerAdv}(\Phi)=4^{-n}\sum_{\theta,x}\langle\psi_{\theta,x}\otimes\psi_{\theta,x}|\,\Phi(|\psi_{\theta,x}\rangle\langle\psi_{\theta,x}|)\,|\psi_{\theta,x}\otimes\psi_{\theta,x}\rangle,$$
--   the probability that both output registers pass verification for a uniform key.
--
--   For every $n$ and every such channel $\Phi$,
--   $$\operatorname{wiesnerAdv}(\Phi) \le (3/4)^n .$$
-- source:
--   Molina–Vidick–Watrous, Optimal counterfeiting attacks and generalizations for Wiesner's quantum money, https://arxiv.org/abs/1202.4010

import Mathlib
import Definitions.hex_4a.hex_14.Def_CityPRS
import Definitions.hex_1b.hex_02.Def_CityQMoney

namespace CityQMoney

open scoped BigOperators Matrix ComplexOrder
open CityPRS

/-- **Wiesner money: optimal simple counterfeiting** (Molina–Vidick–Watrous, TQC 2012,
arXiv:1202.4010). Every counterfeiter for `n`-qubit Wiesner money, i.e. every
channel `Φ` from one banknote register to two, makes both registers pass verification with
probability at most `(3/4)^n` over a uniform key. -/
theorem wiesner_bound {n : ℕ} (Φ : Channel (Fin n → Bool) ((Fin n → Bool) × (Fin n → Bool)))
    (hΦ : Φ.IsValid) : wiesnerAdv Φ ≤ (3 / 4 : ℝ) ^ n := by
  sorry

end CityQMoney
