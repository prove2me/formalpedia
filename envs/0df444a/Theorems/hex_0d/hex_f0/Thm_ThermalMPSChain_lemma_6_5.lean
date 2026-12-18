-- Prove2me | Theorems.hex_0d.hex_f0.Thm_ThermalMPSChain_lemma_6_5
-- name    : ThermalMPSChain.lemma_6_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:48:40.483854+00:00
-- url     : https://prove2.me/theorems/0df0b028-a3ef-5a00-800e-3376af8b1fec
-- title:
--   Lemma 6.5 — the symmetrized (I+zP)(I+cA)(I+z′P′)† pins qubit 1: Σ w_j|s_j⟩⟨s_j| ⊗ (I + c_jB_j)
-- statement:
--   On a chain of $n+1$ qubits, let $0<\delta\le1/7$, let $P,P',A$ be Pauli strings supported in $[\ell],[\ell'],[a]$ with $\ell,\ell'\ge0$, $a\in\{0,\dots,n+1\}$, $[0]=\emptyset$, let $z,z'\in\mathbb C$ with $|z|\le\delta^\ell$, $|z'|\le\delta^{\ell'}$, and $c\in[-\delta^a,\delta^a]$. Then
--   $$\tfrac12\big[(I+zP)(I+cA)(I+z'P')^\dagger+(I+z'P')(I+cA)(I+zP)^\dagger\big]=\sum_{j=1}^Nw_j|s_j\rangle\langle s_j|\otimes(I+c_jB_j)$$
--   for some integer $N$, weights $w_j\ge0$, single-qubit stabilizer states $|s_j\rangle\in\{|0\rangle,|1\rangle,|+\rangle,|-\rangle,|+i\rangle,|-i\rangle\}$, integers $b_j\in\{0,\dots,n+1\}$, Pauli strings $B_j$ supported in $[2,b_j]$, and reals $c_j$ with $|c_j|\le\delta^{b_j-1}$ (an integer power, $\delta^{-1}$ when $b_j=0$). Moreover, when $\ell,\ell'\ge1$ all $b_j$ can be taken $\ge1$.
--
--   Differences from the source:
--   - encoding: a chain of n ≥ 1 qubits → a chain of n + 1 qubits, n ≥ 0; reason: the first qubit is split off (`pinFirst`, `Fin.tail`); same instances
--   - reading: ℓ, ℓ′ and b_j unranged (only a ∈ {0, …, n} is ranged, with [0] = ∅) → ℓ, ℓ′ any natural numbers, b_j a natural number ≤ n + 1, δ^{b_j−1} an integer power; reason: [ℓ] and [2, b_j] are the paper's site intervals ([0] = ∅); a string on n + 1 qubits is supported in [n + 1], so larger b_j add nothing
--   - generalization: no lower bound on b_j → additionally, b_j ≥ 1 for every j whenever ℓ, ℓ′ ≥ 1; reason: the form Lemma 6.6 and Theorem 6.3 need (they re-feed I + c_jB_j as I + cA with a = b_j − 1); the source statement is the clause without it, and it fails at ℓ = ℓ′ = 0 (P = P′ = I, z = e^{2πi/3}, z′ = e^{−2πi/3}, a = 0, c = 0 give −½·I, which no sum with b_j ≥ 1, |c_j| ≤ 1 equals)
-- source:
--   Bakshi, Choi, Pilatowsky-Cameo, Entanglement in quantum spin chains is strictly finite at any temperature, arXiv:2602.13386v2, Lemma 6.5, p. 16 (PDF p. 18)

import Mathlib
import Definitions.hex_7d.hex_96.Def_ThermalMPSChain_Chain
import Definitions.hex_7c.hex_34.Def_ThermalMPSChain_Stabilizer
set_option autoImplicit false

open scoped BigOperators Matrix Nat

namespace ThermalMPSChain

open Classical

/-- **Lemma 6.5.** arXiv:2602.13386v2, Lemma 6.5, p. 16.

On a chain of `n + 1` qubits, let `0 < δ ≤ 1/7`, `ℓ, ℓ' ≥ 0`, `a ∈ {0, …, n+1}`, let
`P, P', A` be Pauli strings supported in `[ℓ]`, `[ℓ']`, `[a]` (`[0] = ∅`), `z, z'` complex with
`|z| ≤ δ^ℓ`, `|z'| ≤ δ^{ℓ'}`, and `c ∈ [-δ^a, δ^a]`. Then
`½[(I + zP)(I + cA)(I + z'P')† + (I + z'P')(I + cA)(I + zP)†] = ∑_{j=1}^N w_j |s_j⟩⟨s_j| ⊗ (I + c_j B_j)`
for some `N`, weights `w_j ≥ 0`, single-qubit stabilizer states `|s_j⟩`, integers
`b_j ∈ {0, …, n+1}`, Pauli strings `B_j` on qubits `2, …, n+1` supported in `[2, b_j]`, and reals
`c_j` with `|c_j| ≤ δ^{b_j - 1}` (an integer power: `δ^{-1}` when `b_j = 0`). Moreover, when
`ℓ, ℓ' ≥ 1` the `b_j` can be taken `≥ 1`.

**Formalization Note.** `B_j : Fin n → Fin 4` labels qubits `2, …, n+1` (index `i` is qubit
`i + 2`); "supported in `[2, b_j]`" is `B_j i = 0` whenever `b_j ≤ i + 1`. The last clause
(`b_j ≥ 1` when `ℓ, ℓ' ≥ 1`) is the form used by Lemma 6.6 and Theorem 6.3; it fails at
`ℓ = ℓ' = 0`, where `b_j = 0` is needed. -/
theorem lemma_6_5 (n : ℕ) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 7) (ℓ ℓ' a : ℕ)
    (ha : a ≤ n + 1)
    (P P' A : Fin (n + 1) → Fin 4) (hP : PauliSupportedIn P ℓ) (hP' : PauliSupportedIn P' ℓ')
    (hA : PauliSupportedIn A a) (z z' : ℂ) (hz : ‖z‖ ≤ δ ^ ℓ) (hz' : ‖z'‖ ≤ δ ^ ℓ') (c : ℝ)
    (hc : |c| ≤ δ ^ a) :
    ∃ (N : ℕ) (w : Fin N → ℝ) (s : Fin N → Fin 6) (b : Fin N → ℕ) (B : Fin N → Fin n → Fin 4)
      (cj : Fin N → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∀ j, b j ≤ n + 1) ∧ (1 ≤ ℓ → 1 ≤ ℓ' → ∀ j, 1 ≤ b j) ∧
      (∀ j, ∀ i : Fin n, b j ≤ i.val + 1 → B j i = 0) ∧ (∀ j, |cj j| ≤ δ ^ ((b j : ℤ) - 1)) ∧
      (1 / 2 : ℂ) •
          ((1 + z • pauliString P) * (1 + (c : ℂ) • pauliString A) *
              (1 + z' • pauliString P')ᴴ +
            (1 + z' • pauliString P') * (1 + (c : ℂ) • pauliString A) *
              (1 + z • pauliString P)ᴴ) =
        ∑ j, (w j : ℂ) • pinFirst (s j) (1 + (cj j : ℂ) • pauliString (B j)) := by sorry

end ThermalMPSChain
