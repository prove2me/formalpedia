-- Prove2me | Theorems.hex_3a.hex_46.Thm_QCTradeoff_prop_4_1
-- name    : QCTradeoff.prop_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:25:46.566129+00:00
-- url     : https://prove2.me/theorems/3a46e858-213f-5f7f-bab0-d6ff18b54d90
-- title:
--   Proposition 4.1 — trade-off coding with fidelity $1-4|I||J|/\delta^2$ on typical sequences and explicit classical and quantum costs
-- statement:
--   There are absolute constants $K,K'$ with the following property. Let $E=\{|\phi_i\rangle,p_i\}_{i\in I}$ be a valid ensemble on $\mathbb C^d$, $p(\cdot|\cdot):I\to J$ a classical channel into a finite alphabet $J$, and consider the tripartite state $\rho=\sum_ip_i|i\rangle\langle i|^A\otimes|\phi_i\rangle\langle\phi_i|^B\otimes\sum_jp(j|i)|j\rangle\langle j|^C$. Then for every block length $n\ge1$ and every $\delta>0$ there exists a visible code $(E,D)$ such that
--   $$\forall I\in T_{p,\delta}\qquad F\big(|\phi_I\rangle\langle\phi_I|,(D\circ E)(I)\big)\ge1-\frac{4|I||J|}{\delta^2},$$
--   using $nS(A:C)+nK|I||J|\eta(\delta/\sqrt n)+K'|I||J|\log(n+1)$ classical bits and $nS(A:B|C)+n\cdot3d|I||J|\eta(2\delta|I||J|/\sqrt n)+d|J|\log(n+1)$ qubits ($\log_2$ of the register dimensions).
--
--   Differences from the source:
--   - encoding: "classical bits", "quantum bits" of the code → log₂ d_C and log₂ d_B bounded by the printed expressions; reason: Definition 2.3 measures resources by log dim of the registers
--   - encoding: block length n → hypothesis 1 ≤ n; reason: T_{p,δ} and η(δ/√n) are defined for n ≥ 1
--   - encoding: K and K′ absolute constants → ∃ K K′ quantified before the alphabets, the ensemble, d, the channel, n and δ; reason: "absolute" means independent of all of these
--   - encoding: squared fidelity F(ρ, ω) of Eq. (6) → ⟨ϕ|ρ|ϕ⟩ against the pure state |ϕ⟩ (Eq. (7)); reason: every fidelity in the statement has a pure second argument, where (6) and (7) agree
--   - encoding: S(A : C), S(A : B|C) of the state (17) (Eqs. (18)-(19)) → H(l : j) and Σ_j q_j χ(E_j) (the expressions of p. 10 and Eq. (21)); reason: the paper's own identities for the cq state (17); same values
--   - encoding: visible encoder "an arbitrary association of input states to output states" (p. 7) of the form (9), CPTP decoder → cq encoding I ↦ Σ_j p(j|I) ω_{I,j} ⊗ |j⟩⟨j| on registers Fin d_B, Fin d_C of any size; decoder a Kraus-form channel; reason: Eq. (9) is the most general encoder output with a classical register; every CPTP map has a finite Kraus form
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Proposition 4.1, p. 20

import Mathlib
import Definitions.hex_9f.hex_50.Def_QCTradeoff_VisibleCode

set_option autoImplicit false

open Matrix

namespace QCTradeoff

/-- **Proposition 4.1** (arXiv:quant-ph/0204038v1, p. 20). There are absolute constants `K, K'` such that
for every valid ensemble `E = {|ϕ_i⟩, p_i}_{i ∈ ι}` on `ℂ^d` (`d = |H|`), every classical channel
`p(·|·) : ι → J`, every block length `n ≥ 1` and every `δ > 0` there is a visible code `(E, D)` with
`F(|ϕ_I⟩⟨ϕ_I|, (D ∘ E)(I)) ≥ 1 − 4|ι||J|/δ²` for every typical `I ∈ T_{p,δ}`, using
`nS(A : C) + nK|ι||J|η(δ/√n) + K'|ι||J| log(n + 1)` classical bits and
`nS(A : B|C) + n·3d|ι||J|η(2δ|ι||J|/√n) + d|J| log(n + 1)` qubits, where `S(A : C)`, `S(A : B|C)` are
those of `∑_i p_i |i⟩⟨i| ⊗ |ϕ_i⟩⟨ϕ_i| ⊗ ∑_j p(j|i) |j⟩⟨j|`. -/
theorem prop_4_1 : ∃ K K' : ℝ, ∀ {ι J H : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
    [Fintype H] [DecidableEq H] (E : Ensemble ι H), E.IsValid →
    ∀ ch : ι → J → ℝ, IsStochastic ch → ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ →
    ∃ c : VisibleCode ι H n,
      (∀ I ∈ typicalSet E.p n δ,
        1 - 4 * (Fintype.card ι * Fintype.card J : ℝ) / δ ^ 2 ≤ fid (blockVec E.ψ I) (c.output I)) ∧
      Real.logb 2 c.dC ≤ n * infoAC E.p ch +
        n * K * (Fintype.card ι * Fintype.card J : ℝ) * eta (δ / Real.sqrt n) +
        K' * (Fintype.card ι * Fintype.card J : ℝ) * Real.logb 2 (n + 1) ∧
      Real.logb 2 c.dB ≤ n * condMI E.p ch (fun i _ => proj (E.ψ i)) +
        n * (3 * Fintype.card H * (Fintype.card ι * Fintype.card J : ℝ) *
          eta (2 * δ * (Fintype.card ι * Fintype.card J : ℝ) / Real.sqrt n)) +
        Fintype.card H * (Fintype.card J : ℝ) * Real.logb 2 (n + 1) := by sorry

end QCTradeoff
