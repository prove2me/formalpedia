-- Prove2me | Theorems.hex_27.hex_eb.Thm_QChanStein_theorem_2_4
-- name    : QChanStein.theorem_2_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:01.563926+00:00
-- url     : https://prove2.me/theorems/27eb9db6-c05a-5a4f-9b41-1eefd1f06c34
-- title:
--   Theorem 2.4 — channel Stein theorem for parallel, adaptive and general testers, with exponential strong converse
-- statement:
--   **Theorem 2.4 (Channel Stein theorem and exponential strong converse).** For every pair of finite-dimensional CPTP maps $\mathcal N,\mathcal M:A\to B$, every fixed $\varepsilon\in(0,1)$, and every $S\in\{\mathrm{par},\mathrm{ada},\mathrm{gen}\}$,
--   $$\lim_{n\to\infty}\frac1nD^{\varepsilon,S}_H(\mathcal N^{\otimes n}\|\mathcal M^{\otimes n})=D^\infty(\mathcal N\|\mathcal M)\qquad(2.13).$$
--   Equality holds also when the rate is infinite. If the rate is finite, then for every $r>D^\infty(\mathcal N\|\mathcal M)$ there exist $c>0$ and $n_0$, depending only on the channels and $r$, such that every general tester with $b\le e^{-nr}$ satisfies $a\le e^{-cn}$ for all $n\ge n_0$. Here $D^{\varepsilon,S}_H=-\log\beta^S_\varepsilon$ with the tester classes of Definitions 2.1-2.3 and $-\log0=+\infty$, $(a,b)$ is the acceptance pair (2.8), and $D^\infty$ is the regularized channel relative entropy (2.11).
--
--   Differences from the source:
--   - encoding: A, B nonzero finite-dimensional systems → [Nonempty a]; B nonzero follows from trace preservation; reason: excludes only a zero-dimensional input, where no channel or tester is meaningful
--   - encoding: extended values in (−∞, +∞] with −log 0 = +∞ → EReal; β, probabilities in exponents and exp of divergences in [0, ∞] (ENNReal, ENNReal.log 0 = ⊥, EReal.exp); reason: Lean convention; same values
--   - encoding: operators on A^nB^n (A factors first) and J^C = (id_A ⊗ C)(|Γ⟩⟨Γ|) (2.1) → matrices indexed by (Fin n → a) × (Fin n → b); choiAB C is the published choi C (indexed b × a) with its factors swapped; reason: relabelling of the same basis; no instance changes
--   - encoding: channel divergences: sup over pure ψ_RA with R ≃ A (2.10), regularization lim_k = sup_k (2.11) → published stabDiv (references ℂ^{k+1} of every dimension) and regDiv (supremum over n ≥ 1); reason: the paper states that both give the same value (p. 5)
--   - encoding: sequences in n ≥ 1 with factor 1/n → sequences on ℕ with (n : ℝ)⁻¹; reason: the n = 0 term does not affect limits
--   - encoding: acceptance pair a = Tr[T1 (J^N)^{⊗n}], b = Tr[T1 (J^M)^{⊗n}] (2.8) → accProb N n T.1, accProb M n T.1 (real part of the trace); reason: the trace of a product of positive semidefinite matrices is real
--   - encoding: S ∈ {par, ada, gen} → ∀ S : TesterClass (parTesters, adaTesters, genTesters); reason: the three classes of Definitions 2.1-2.3
--   - encoding: 'if the rate is finite' → hypothesis regRelEnt N M < ⊤; reason: by the first clause the rate is D^∞(N‖M)
-- source:
--   arXiv:2609.30268v1, Theorem 2.4, p. 5

import Mathlib
import Definitions.hex_0d.hex_a6.Def_QChanStein_Smoothing

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

namespace QChanStein

open RegChannelRenyi

/-- Theorem 2.4 (Channel Stein theorem and exponential strong converse), arXiv:2609.30268v1,
p. 5. For CPTP `N, M : A → B` and fixed `ε ∈ (0,1)`: for every class `S ∈ {par, ada, gen}`,
`(1/n) D^{ε,S}_H(N^{⊗n}‖M^{⊗n}) → D^∞(N‖M)` in `[−∞, +∞]` (the limit `+∞` included); and if
`D^∞(N‖M) < ∞`, then for every `r > D^∞(N‖M)` there are `c > 0` and `n₀` such that every general
`n`-slot tester with `b ≤ e^{−nr}` has `a ≤ e^{−cn}` for all `n ≥ n₀`. -/
theorem theorem_2_4 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ S : TesterClass,
      Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * DH S ε n N M) atTop
        (𝓝 (regRelEnt N M))) ∧
    (regRelEnt N M < ⊤ → ∀ r : ℝ, regRelEnt N M < (r : EReal) →
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ T ∈ genTesters a b n,
        accProb M n T.1 ≤ Real.exp (-((n : ℝ) * r)) →
        accProb N n T.1 ≤ Real.exp (-(c * n))) := by sorry

end QChanStein
