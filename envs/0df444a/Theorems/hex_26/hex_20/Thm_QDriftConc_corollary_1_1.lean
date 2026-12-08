-- Prove2me | Theorems.hex_26.hex_20.Thm_QDriftConc_corollary_1_1
-- name    : QDriftConc.corollary_1_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:59.995067+00:00
-- url     : https://prove2.me/theorems/2620e287-8917-5272-a0fc-0ea1f2ef9748
-- title:
--   Corollary 1.1 — expected worst-case error of a qDRIFT instance is $\lesssim\sqrt{nt^2\lambda^2/N}$
-- statement:
--   There is an absolute constant $C>0$ such that for every $n\ge1$, every $n$-qubit Hamiltonian $H=\sum_{j=1}^Lh_j$ (Hermitian terms, $\lambda>0$), every $t>0$ and every $N\ge1$, the qDRIFT product formula $V_N\cdots V_1$ (Eq. (4)) satisfies
--   $$\mathbb E\Big[\max_{|\psi\rangle}\max_{\|O\|\le1}\big|\langle O\rangle_{V_N\cdots V_1|\psi\rangle}-\langle O\rangle_{e^{-itH}|\psi\rangle}\big|\Big]\le C\sqrt{\frac{nt^2\lambda^2}{N}},$$
--   where $\langle O\rangle_{|\phi\rangle}=\langle\phi|O|\phi\rangle$, $|\psi\rangle$ ranges over unit vectors and $O$ over all operators with $\|O\|\le1$.
--
--   Differences from the source:
--   - reading: ≲ / Ω(·) / 'a (modest) numerical constant' suppress absolute constants → ∃ C > 0 quantified before n, the Hamiltonian, t, ε, δ, N; reason: one absolute constant, independent of every parameter
--   - generalization: '≲ applies in the large-N regime' → every N ≥ 1; reason: for N < n the error is ≤ 4tλ ≤ 4√(nt²λ²/N); the large-N case is included
--   - encoding: max over states/observables, real-valued errors → suprema and expectations of suprema valued in ℝ≥0∞ (true suprema), compared with ENNReal.ofReal of the real bound; reason: avoids the junk value of a real sSup; the bounds are nonnegative so the comparison is the real one
--   - encoding: λ = Σ_j ‖h_j‖ with the qDRIFT law p_j = ‖h_j‖/λ (division by λ) → hypothesis 0 < λ; a term with h_j = 0 has p_j = 0 and is never drawn; reason: λ = 0 makes the qDRIFT law undefined (x/0); excludes only the empty/zero Hamiltonian, where the protocol is not defined
--   - encoding: V_N, …, V_1 i.i.d. copies of the qDRIFT step (Eq. (4)); Pr and E over the N draws → runs ω ∈ (Fin L)^N with probability Π_k p_{ω_k}; Pr and E are the finite sums qdriftProb, qdriftExp/qdriftExpE; reason: this is exactly the product law of N independent draws of Algorithm 0.1
--   - encoding: n-qubit Hilbert space (ℂ²)^{⊗n} → ℂ^{2^n} (Fin (2^n)), n ≥ 1; reason: same space up to the choice of basis order; every quantity is unitarily invariant
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Corollary 1.1 (p. 4)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic
import Definitions.hex_35.hex_a8.Def_QDriftConc_QDrift

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Corollary 1.1** (qDRIFT: error bound in diamond distance, p. 4). There is an absolute
constant `C > 0` such that for every `n`-qubit Hamiltonian `H = Σ_j h_j` with `λ > 0`, every
`t > 0` and every `N ≥ 1`, the qDRIFT product formula `V_N ⋯ V_1` satisfies
`E[max_{|ψ⟩} max_{‖O‖ ≤ 1} |⟨O⟩_{V_N⋯V_1|ψ⟩} − ⟨O⟩_{exp(−itH)|ψ⟩}|] ≤ C √(nt²λ²/N)`. -/
theorem corollary_1_1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (L : ℕ) (h : Fin L → Op (2 ^ n)), (∀ j, (h j).IsHermitian) →
        0 < lam h → ∀ t : ℝ, 0 < t → ∀ N : ℕ, 1 ≤ N →
          qdriftExpE h N (fun ω => worstErr (qdriftProduct h t N ω)
              (hamEvol (hamiltonian h) t)) ≤
            ENNReal.ofReal (C * Real.sqrt (n * t ^ 2 * lam h ^ 2 / N)) := by sorry

end QDriftConc
