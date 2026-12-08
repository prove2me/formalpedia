-- Prove2me | Theorems.hex_38.hex_c3.Thm_QDriftConc_theorem_2
-- name    : QDriftConc.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:15.740086+00:00
-- url     : https://prove2.me/theorems/38c368c4-ac42-5520-ab5c-a5d93908b690
-- title:
--   Theorem 2 (corrected: $\delta\le1/2$) — qDRIFT gate complexity for a fixed input: $N\ge Ct^2\lambda^2\log(1/\delta)/\epsilon^2$
-- statement:
--   There is an absolute constant $C>0$ such that for every $n\ge1$:
--   1. for every $n$-qubit Hamiltonian $H=\sum_{j=1}^Lh_j$ (Hermitian terms, $\lambda>0$), every unit vector $\psi$, every $t>0$, $\epsilon>0$, $\delta\in(0,\tfrac12]$ and every $N\ge C\,t^2\lambda^2\log(1/\delta)/\epsilon^2$, with probability at least $1-\delta$,
--   $$\max_{O=O^\dagger,\ \|O\|\le1}\big|\langle O\rangle_{V_N\cdots V_1|\psi\rangle}-\langle O\rangle_{e^{-itH}|\psi\rangle}\big|<\epsilon ;$$
--   2. this maximum is the trace distance of the output states: for unit vectors $u,v$, $\max_{O=O^\dagger,\|O\|\le1}|\langle O\rangle_u-\langle O\rangle_v|=\big\||u\rangle\langle u|-|v\rangle\langle v|\big\|_1$.
--
--   Differences from the source:
--   - correction: δ ∈ (0, 1) with an absolute constant in Ω(t²λ² log(1/δ)/ϵ²) → δ ∈ (0, 1/2]; reason: as δ → 1, log(1/δ) → 0 allows N = 1 for any C; counterexample: H = X + Z (λ = 2), t = 1/2, ψ = |0⟩, ϵ = 0.1: both qDRIFT outputs have half-trace distance 0.550 and 0.459, so the success probability is 0 < 1 − δ; with δ ≤ 1/2, log(1/δ) ≥ log 2 and the proof via Proposition 3.5 applies; excluded cases: δ ∈ (1/2, 1)
--   - reading: N ≥ Ω(t²λ² log(1/δ)/ϵ²) → ∃ C > 0 (before n, H, ψ, t, ϵ, δ, N) with N ≥ C t²λ² log(1/δ)/ϵ²; reason: Ω(·) hides one absolute constant
--   - generalization: ϵ (implicitly in (0, 1)) → every ϵ > 0; reason: the error is at most 2, so large ϵ is covered
--   - reading: 'equivalent to … ϵ-close … in trace distance' → the identity max_{O=O†,‖O‖≤1}|⟨O⟩_u − ⟨O⟩_v| = ‖uu† − vv†‖₁ (full trace norm); reason: the trace distance in the paper's dist⋄ (p. 4) is the full trace norm
--   - encoding: max over states/observables, real-valued errors → suprema and expectations of suprema valued in ℝ≥0∞ (true suprema), compared with ENNReal.ofReal of the real bound; reason: avoids the junk value of a real sSup; the bounds are nonnegative so the comparison is the real one
--   - encoding: λ = Σ_j ‖h_j‖ with the qDRIFT law p_j = ‖h_j‖/λ (division by λ) → hypothesis 0 < λ; a term with h_j = 0 has p_j = 0 and is never drawn; reason: λ = 0 makes the qDRIFT law undefined (x/0); excludes only the empty/zero Hamiltonian, where the protocol is not defined
--   - encoding: V_N, …, V_1 i.i.d. copies of the qDRIFT step (Eq. (4)); Pr and E over the N draws → runs ω ∈ (Fin L)^N with probability Π_k p_{ω_k}; Pr and E are the finite sums qdriftProb, qdriftExp/qdriftExpE; reason: this is exactly the product law of N independent draws of Algorithm 0.1
--   - encoding: n-qubit Hilbert space (ℂ²)^{⊗n} → ℂ^{2^n} (Fin (2^n)), n ≥ 1; reason: same space up to the choice of basis order; every quantity is unitarily invariant
-- source:
--   Chen, Huang, Kueng, Tropp, Concentration for random product formulas, arXiv:2008.11751v4, Theorem 2 (p. 5)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels
import Definitions.hex_6e.hex_12.Def_QDriftConc_Basic
import Definitions.hex_35.hex_a8.Def_QDriftConc_QDrift

open scoped Matrix ComplexOrder ENNReal
open MeasureTheory QDriftCompiler

namespace QDriftConc

/-- **Theorem 2** (qDRIFT: gate complexity for fixed input, p. 5; corrected: `δ ≤ 1/2`). There
is an absolute constant `C > 0` such that for every `n`-qubit Hamiltonian `H = Σ_j h_j` with
`λ > 0`, every input state `|ψ⟩`, every `t > 0`, `ϵ > 0`, `δ ∈ (0, 1/2]` and every
`N ≥ C t²λ² log(1/δ)/ϵ²`, with probability at least `1 − δ` the output `V_N ⋯ V_1|ψ⟩` satisfies
`max_{O = O†, ‖O‖ ≤ 1} |⟨O⟩_{V_N⋯V_1|ψ⟩} − ⟨O⟩_{exp(−itH)|ψ⟩}| < ϵ`. Moreover, this maximum is
the trace distance: for unit vectors `u, v`,
`max_{O = O†, ‖O‖ ≤ 1} |⟨O⟩_u − ⟨O⟩_v| = ‖|u⟩⟨u| − |v⟩⟨v|‖₁`. -/
theorem theorem_2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ), 1 ≤ n →
        (∀ (L : ℕ) (h : Fin L → Op (2 ^ n)), (∀ j, (h j).IsHermitian) → 0 < lam h →
          ∀ ψ : Fin (2 ^ n) → ℂ, IsUnitVec ψ → ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε →
          ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
          ∀ N : ℕ, C * t ^ 2 * lam h ^ 2 * Real.log (1 / δ) / ε ^ 2 ≤ N →
            1 - δ ≤ qdriftProb h N {ω | obsDistHerm (qdriftProduct h t N ω *ᵥ ψ)
                (hamEvol (hamiltonian h) t *ᵥ ψ) < ENNReal.ofReal ε}) ∧
        (∀ u v : Fin (2 ^ n) → ℂ, IsUnitVec u → IsUnitVec v →
          obsDistHerm u v = ENNReal.ofReal (QAlgorithms.traceNorm (pureState u - pureState v))) := by sorry

end QDriftConc
