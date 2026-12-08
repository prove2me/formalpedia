-- Prove2me | Theorems.hex_22.hex_d4.Thm_RedundancyFreeHam_theorem_3
-- name    : RedundancyFreeHam.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:17.620995+00:00
-- url     : https://prove2.me/theorems/22d43ed7-33df-5de9-878f-95ed63cb574a
-- title:
--   Theorem 3: for small $\beta d$, $H_{FK}$ has a unique ground state and a gap $\gamma\to1$
-- statement:
--   Fix the local dimension $D$. For every $0<\varepsilon<1$ there is $c>0$ such that, for every graph of maximum degree at most $d\ge1$, every Hamiltonian $H=\sum_{(i,j)\in E}O_{i,j}$ with Hermitian two-site terms $\|O_{i,j}\|\le1$ and every $\beta\ge0$ with $\beta d\le c$:
--
--   1. the kernel of the Feiguin–Klich Hamiltonian $H_{FK}$ is spanned by the thermofield double $(e^{-\beta H/2}\otimes I)\Psi_{\rm ME}$ (unique ground state, energy zero);
--   2. every nonzero eigenvalue of $H_{FK}$ is at least $\gamma=1-\varepsilon$.
--
--   So for sufficiently small $\beta d$ the gap is bounded away from zero uniformly in the system size and tends to 1 as $\beta d\to0$; adiabatically following $H_{FK}$ prepares the thermofield double of a general Hamiltonian for $\beta\lesssim1/d$.
--
--   Differences from the source:
--   - reading: for sufficiently small βd, a spectral gap γ strictly bounded away from zero, with γ approaching 1 as βd tends to zero → for every ε ∈ (0,1) a threshold c depending only on D and ε, uniform in the system, with nonzero eigenvalues ≥ 1 − ε; reason: 'bounded away from zero' is uniformity in the system; 'approaching 1' is the quantifier over ε
--   - reading: a unique ground state → the kernel of H_FK equals the span of the thermofield double; reason: H_FK ≥ 0 and annihilates the thermofield double, so its ground space is its kernel
--   - encoding: β ≥ 0 implicit → β ≥ 0 stated as a hypothesis; reason: the inverse temperature is nonnegative
--   - reading: a graph of degree at most G; H a sum of edge terms with ‖O_{i,j}‖ ≤ 1 → maximum degree at most d (FKAdmissible); Hermitian terms with ‖O_{i,j}‖ ≤ 1; reason: the printed G is the degree d used in every statement of Section VII; Hamiltonian terms are Hermitian
-- source:
--   arXiv:2610.03697v1, Theorem 3, p. 23 (Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Theorem 3, p. 23)

import Mathlib
import Definitions.hex_a8.hex_20.Def_RedundancyFreeHam_FeiguinKlich

namespace RedundancyFreeHam

/-- **Theorem 3** (arXiv:2610.03697v1, p. 23). For qudits of dimension `D` and sufficiently small
`βd`, the Feiguin–Klich Hamiltonian `H_FK` has a unique ground state — its kernel is spanned by the
thermofield double — and a spectral gap `γ` bounded away from zero uniformly in the system, with
`γ → 1` as `βd → 0`: for every `0 < ε < 1` there is `c > 0` such that `βd ≤ c` gives
`ker H_FK = span Ψ_tf(β)` and every nonzero eigenvalue of `H_FK` at least `1 − ε`. -/
theorem theorem_3 (D : ℕ) : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℝ, 0 < c ∧
      ∀ (n d : ℕ) (G : SimpleGraph (Fin n))
        (O : Fin n → Fin n → Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ),
        1 ≤ d → FKAdmissible G d O → ∀ β : ℝ, 0 ≤ β → β * d ≤ c →
      LinearMap.ker (Matrix.toLin' (fkTotal G O β)) = Submodule.span ℂ {fkTFD G O β} ∧
        ∀ μ ∈ spectrum ℂ (fkTotal G O β), μ ≠ 0 → 1 - ε ≤ μ.re := by sorry

end RedundancyFreeHam
