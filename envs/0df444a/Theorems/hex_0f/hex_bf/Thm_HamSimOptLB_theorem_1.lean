-- Prove2me | Theorems.hex_0f.hex_bf.Thm_HamSimOptLB_theorem_1
-- name    : HamSimOptLB.theorem_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:47.816794+00:00
-- url     : https://prove2.me/theorems/0fbf7372-f95e-5c52-b5a2-4f4d47a61c6c
-- title:
--   Theorem 1 — gate lower bound $G\ge\Omega\big(\min_{0\le K\le L}(Kt+t^2\lambda_K^2/\epsilon)\big)$
-- statement:
--   There are absolute constants $c>0$ and $\epsilon_0>0$ such that the following holds. Let $a_1\ge a_2\ge\dots\ge a_L>0$ with $\sum_ja_j=1$ (Eq. (1)), $t\ge1$ and $\epsilon\in(0,\epsilon_0)$. Then there is a time-dependent Hamiltonian $H(\tau)=\sum_ja_jh_j(\tau)$ on some number $n$ of qubits — piecewise constant on finitely many intervals of $(0,t]$, with every $h_j(\tau)$ Hermitian, $2$-local, of operator norm $\|h_j(\tau)\|=1$, and $h_1(\tau),\dots,h_L(\tau)$ pairwise distinct — such that: letting $\mathcal U_H$ be the channel of the ideal evolution $\mathcal T\exp(-i\int_0^tH(\tau)\,d\tau)$, if a channel $\mathcal E_H$ using $G$ two-qubit gates (Appendix C) satisfies
--   $$\tfrac12\|\mathcal E_H(\rho)-\mathcal U_H(\rho)\|_1\le\epsilon\tag{10}$$
--   for all density matrices $\rho$, then
--   $$G\ge c\min_{0\le K\le L}\Big(Kt+\frac{t^2\lambda_K^2}{\epsilon}\Big).\tag{11}$$
--
--   Differences from the source:
--   - reading: G ≥ Ω(min_{0≤K≤L}(Kt + t²λ_K²/ϵ)) for sufficiently small ϵ → ∃ c > 0, ∃ ϵ₀ > 0 (absolute, quantified before L, a, t, ϵ and the simulation) with c · splitCost a t ϵ ≤ G for all ϵ ∈ (0, ϵ₀); reason: the standard reading of Ω with absolute constants; the lemmas give the additive form cost + C ≥ c·min, and for t ≥ 1 the min is ≥ 1 while zero cost is impossible for small ϵ0 (with nothing connected/queried, the head bound (C45)/(D26) and Σ a_j = 1 force ϵ above an absolute constant), so the multiplicative form follows
--   - reading: 'Given t' with the convention t ≥ 1 (p. 2); the hard instances of Definitions B.3-B.4 use a positive integer t → every real t with 1 ≤ t; reason: the paper's standing convention is t ≥ 1 real; a non-integer t uses ⌈t⌉ blocks of duration t/⌈t⌉ (block coefficients (t/⌈t⌉)a_j ≤ 1 ≤ π/2), and the comparison (B10)-(B15) goes through with factor 1/4; for t < 1 the multiplicative form fails (t ≤ ϵ lets the identity channel succeed)
--   - generalization: there exists H(τ) = Σ_j a_j h_j(τ) with ‖h_j(τ)‖ = 1 (each h_j a distinct k-local Hermitian operator, k ≥ 2, Eq. (1)) → ∃ n and H : PWHamiltonian (Fin n) L with H.IsAdmissible t: additionally piecewise constant on a finite partition 0 = τ_0 < … < τ_m = t and every term 2-local; reason: a stronger existential: such an H is in particular a Hamiltonian of the source's form (2-local implies k-local for every k ≥ 2), and the paper's witness (Definition B.3 with ⌈t⌉ blocks) has all these properties
--   - encoding: a_1 ≥ a_2 ≥ … ≥ a_L > 0, Σ_j a_j = 1 (Eq. (1)) → IsCoeffVec a: Antitone a, ∀ i, 0 < a i, Σ a = 1; reason: Lean convention; same vectors (L ≥ 1 is forced by Σ a = 1)
--   - encoding: E_H = Σ_r p_r E_{H,r}, each E_{H,r}(ρ) = tr_{A_r}(W_r(ρ ⊗ |0⟩⟨0|_{A_r})W_r†) with at most G two-qubit gates and any number of one-qubit gates (C1) → IsGateChannel G E: a finite convex combination of dilationChannel W_r, gates unitaries on 1 or 2 qubits, twoQubitCount W_r ≤ G; reason: the paper's mixture is a finite sum Σ_r p_r; any mixture over a larger index set is approximated by finite ones within any δ > 0, and the bound is continuous in ϵ, so no instance is lost
--   - encoding: ideal time evolution T exp(−i∫_0^t H(τ)dτ) → PWHamiltonian.evolution: ordered product e^{−i(τ_m−τ_{m−1})H(τ_m)} ⋯ e^{−i(τ_1−τ_0)H(τ_1)}; reason: for a piecewise-constant H the time-ordered exponential is this ordered product, the first piece acting first
--   - encoding: ½‖X − Y‖₁ for all density matrices ρ of the system → SparseHamSim.traceDist (½ · sum of singular values) for all ρ with IsDensity ρ (PSD, trace 1); reason: Lean convention; same quantity
--   - encoding: 1-based coefficients a_1, …, a_L and λ_K = Σ_{j>K} a_j → a : Fin L → ℝ (0-based, a_j = a ⟨j−1, _⟩), tailMass a K = Σ over 0-based i ≥ K; reason: Lean convention; same values
--   - encoding: min over 0 ≤ K ≤ L → splitCost: Finset.inf' over the nonempty Finset.range (L + 1); reason: the minimum of finitely many reals; K = 0 and K = L included
-- source:
--   A. Zlokapa, R. R. Allen, A. W. Harrow, Optimal Lower Bounds for Hamiltonian Simulation, arXiv:2607.19852v1, Theorem 1, p. 3

import Mathlib
import Definitions.hex_32.hex_58.Def_SparseHamSim_TraceDist
import Definitions.hex_9f.hex_b0.Def_HamSimOptLB_GateModel
import Definitions.hex_42.hex_14.Def_HamSimOptLB_TimeEvolution

namespace HamSimOptLB

open SparseHamSim

/-- **Theorem 1** (Gate lower bound; arXiv:2607.19852v1, Theorem 1, p. 3). There are absolute
constants `c > 0` and `ϵ₀ > 0` such that for every coefficient vector `a_1 ≥ ⋯ ≥ a_L > 0`,
`∑_j a_j = 1` (Eq. (1)), every time `t ≥ 1` and every `ϵ ∈ (0, ϵ₀)` there is a time-dependent
Hamiltonian `H(τ) = ∑_j a_j h_j(τ)` on some number `n` of qubits — piecewise constant on finitely many
intervals of `(0, t]`, with every `h_j(τ)` Hermitian, 2-local, of operator norm `1`, and the terms
pairwise distinct — such that every channel `E` using `G` two-qubit gates (`IsGateChannel G E`) with
`½‖E(ρ) − U_H(ρ)‖₁ ≤ ϵ` for all density matrices `ρ` (Eq. (10)), where `U_H` is the time-ordered
evolution `T exp(−i∫_0^t H(τ)dτ)`, satisfies `G ≥ c · min_{0≤K≤L}(Kt + t²λ_K²/ϵ)` (Eq. (11)). -/
theorem theorem_1 :
    ∃ c > (0 : ℝ), ∃ ϵ₀ > (0 : ℝ), ∀ (L : ℕ) (a : Fin L → ℝ), IsCoeffVec a →
      ∀ t : ℝ, 1 ≤ t → ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀ →
      ∃ (n : ℕ) (H : PWHamiltonian (Fin n) L), H.IsAdmissible t ∧
        ∀ (G : ℕ) (E : Op (Fin n) → Op (Fin n)), IsGateChannel G E →
          (∀ ρ : Op (Fin n), IsDensity ρ → traceDist (E ρ) (conjBy (H.evolution a) ρ) ≤ ϵ) →
          c * splitCost a t ϵ ≤ (G : ℝ) := by sorry

end HamSimOptLB
