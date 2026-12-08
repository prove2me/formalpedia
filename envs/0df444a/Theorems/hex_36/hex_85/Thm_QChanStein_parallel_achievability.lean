-- Prove2me | Theorems.hex_36.hex_85.Thm_QChanStein_parallel_achievability
-- name    : QChanStein.parallel_achievability
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:00.740486+00:00
-- url     : https://prove2.me/theorems/36854eb1-4200-5eae-a662-92d248349cce
-- title:
--   Parallel achievability (4.1) $\liminf\frac1nD^{\varepsilon,S}_H\ge D^\infty$ and the infinite-rate case (Section 4, p. 8)
-- statement:
--   Let $\mathcal N,\mathcal M:A\to B$ be CPTP and $\varepsilon\in(0,1)$. For every $S\in\{\mathrm{par},\mathrm{ada},\mathrm{gen}\}$,
--   $$\liminf_{n\to\infty}\frac1nD^{\varepsilon,S}_H(\mathcal N^{\otimes n}\|\mathcal M^{\otimes n})\ge D^\infty(\mathcal N\|\mathcal M)\qquad(4.1).$$
--   If Choi support inclusion fails ($\operatorname{supp}J^{\mathcal N}\not\subseteq\operatorname{supp}J^{\mathcal M}$), let $P_0$ be the projection onto $\ker J^{\mathcal M}$ and $q_0=\operatorname{Tr}(P_0\rho)$ with $\rho=J^{\mathcal N}/d_A$. Then $q_0>0$; for every $n\ge1$ there is a parallel tester with $b=0$ and $a=1-(1-q_0)^n$; hence $D^{\varepsilon,\mathrm{par}}_H(\mathcal N^{\otimes n}\|\mathcal M^{\otimes n})=+\infty$ for all sufficiently large $n$ (the operational rate is $+\infty$); and $D(\mathcal N\|\mathcal M)=D^\infty(\mathcal N\|\mathcal M)=+\infty$.
--
--   Differences from the source:
--   - encoding: A, B nonzero finite-dimensional systems → [Nonempty a]; B nonzero follows from trace preservation; reason: excludes only a zero-dimensional input, where no channel or tester is meaningful
--   - encoding: extended values in (−∞, +∞] with −log 0 = +∞ → EReal; β, probabilities in exponents and exp of divergences in [0, ∞] (ENNReal, ENNReal.log 0 = ⊥, EReal.exp); reason: Lean convention; same values
--   - encoding: operators on A^nB^n (A factors first) and J^C = (id_A ⊗ C)(|Γ⟩⟨Γ|) (2.1) → matrices indexed by (Fin n → a) × (Fin n → b); choiAB C is the published choi C (indexed b × a) with its factors swapped; reason: relabelling of the same basis; no instance changes
--   - encoding: channel divergences: sup over pure ψ_RA with R ≃ A (2.10), regularization lim_k = sup_k (2.11) → published stabDiv (references ℂ^{k+1} of every dimension) and regDiv (supremum over n ≥ 1); reason: the paper states that both give the same value (p. 5)
--   - encoding: sequences in n ≥ 1 with factor 1/n → sequences on ℕ with (n : ℝ)⁻¹; reason: the n = 0 term does not affect limits
--   - encoding: acceptance pair a = Tr[T1 (J^N)^{⊗n}], b = Tr[T1 (J^M)^{⊗n}] (2.8) → accProb N n T.1, accProb M n T.1 (real part of the trace); reason: the trace of a product of positive semidefinite matrices is real
--   - encoding: P0 projects onto ker σ with σ = J^M/d_A; q0 = Tr(P0 ρ), ρ = J^N/d_A → P0 = specProj {0} (choi M); q0 = Re Tr(P0 · choi N)/d_A; reason: ker(J^M/d_A) = ker J^M and the trace is invariant under the factor swap; same number
--   - encoding: the operational rate is +∞ for each fixed ε > 0 → D^{ε,par}_H(N^{⊗n}‖M^{⊗n}) = ⊤ for all large n; reason: b = 0 and a = 1 − (1 − q0)^n ≥ 1 − ε eventually make β^par_ε = 0
--   - encoding: D(N‖M) = +∞, settling the infinite-rate case → stabDiv 1 N M = ⊤ and regRelEnt N M = ⊤; reason: D^∞ ≥ D by (2.11); both values are stated
-- source:
--   arXiv:2609.30268v1, Parallel achievability (4.1) and the infinite-rate case (Section 4, p. 8), p. 8

import Mathlib
import Definitions.hex_0d.hex_a6.Def_QChanStein_Smoothing

set_option autoImplicit false

open Matrix ComplexOrder MatrixMap Filter Topology Kronecker

namespace QChanStein

open RegChannelRenyi

/-- Parallel achievability (4.1) and the infinite-rate case (arXiv:2609.30268v1, Section 4,
p. 8). For `ε ∈ (0,1)` and every class `S`, `liminf_n (1/n) D^{ε,S}_H(N^{⊗n}‖M^{⊗n}) ≥ D^∞(N‖M)`.
If `supp J^N ⊄ supp J^M`, put `q₀ = Tr(P₀ ρ)` with `ρ = J^N/d_A` and `P₀` the projection onto
`ker J^M`: then `q₀ > 0`, for every `n ≥ 1` a parallel test has `b = 0` and `a = 1 − (1 − q₀)^n`,
the parallel rate is `+∞` (eventually `D^{ε,par}_H = +∞`), and `D(N‖M) = D^∞(N‖M) = +∞`. -/
theorem parallel_achievability {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a]
    (N M : MatrixMap a b ℂ) (hN : IsCPTP N) (hM : IsCPTP M)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ S : TesterClass,
      regRelEnt N M ≤ liminf (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * DH S ε n N M) atTop) ∧
    (¬ SuppLE (choi N) (choi M) →
      0 < (specProj {0} (choi M) * choi N).trace.re / Fintype.card a ∧
      (∀ n : ℕ, 1 ≤ n → ∃ T ∈ parTesters a b n, accProb M n T.1 = 0 ∧
        accProb N n T.1 =
          1 - (1 - (specProj {0} (choi M) * choi N).trace.re / Fintype.card a) ^ n) ∧
      (∀ᶠ n in atTop, DH .par ε n N M = ⊤) ∧
      stabDiv 1 N M = ⊤ ∧ regRelEnt N M = ⊤) := by sorry

end QChanStein
