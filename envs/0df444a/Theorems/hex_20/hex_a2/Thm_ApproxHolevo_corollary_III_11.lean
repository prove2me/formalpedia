-- Prove2me | Theorems.hex_20.hex_a2.Thm_ApproxHolevo_corollary_III_11
-- name    : ApproxHolevo.corollary_III_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:15:28.447047+00:00
-- url     : https://prove2.me/theorems/20a27a2e-a66d-5505-871f-8a5bbd84573c
-- title:
--   Corollary III.11: capacity bounds from the Hadamard parameters $\mathrm{Had}(\mathcal N)$ and $\mathrm{Had}_S(\mathcal N)$
-- statement:
--   Let $\mathcal N:A\to B$ be a quantum channel, $\varepsilon=\mathrm{Had}(\mathcal N)$ and $\varepsilon_S=\mathrm{Had}_S(\mathcal N)$ for a fixed overcomplete collection $S=\{|\psi_k\rangle_A\}_k$ ($K=|B|$). Then
--   $$C(\mathcal N)\le\chi(\mathcal M)+2\varepsilon\log|B|+g(\varepsilon)\le\chi(\mathcal N)+3\varepsilon\log|B|+2g(\varepsilon)\le\chi(\mathcal N)+3\varepsilon_S\log|B|+2g(\varepsilon_S),$$
--   where $\mathcal M$ is the Hadamard channel achieving the minimum in Definition III.9; also $C(\mathcal N)\le\chi(\mathcal M_S)+2\varepsilon_S\log|B|+g(\varepsilon_S)$ with $\mathcal M_S\in\mathcal H_S$ achieving the minimum in (14). The Lean statement has five parts: (i) a Hadamard $\mathcal M$ with $\frac12\|\mathcal N-\mathcal M\|_\diamond=\mathrm{Had}(\mathcal N)$ exists; (ii) the first two inequalities hold for every Hadamard $\mathcal M$ and every $\varepsilon\in[0,1]$ with $\frac12\|\mathcal N-\mathcal M\|_\diamond\le\varepsilon$; (iii) the third inequality; (iv) a minimizer $\mathcal M_S=\Gamma*[\cdot]_S$ of (14) exists; (v) the last bound holds for every minimizer $\mathcal M_S$.
--
--   Differences from the source:
--   - reading: "M is the Hadamard channel achieving the minimum in Definition III.9" and "M_S achieving the minimum in (14)" → conjuncts (i) and (iv) assert that the minima are attained; reason: the corollary presupposes these minimizers
--   - generalization: the chain for the minimizer M with ε = Had(N) → the first two inequalities for every Hadamard M and every ε ∈ [0,1] with ½‖N − M‖⋄ ≤ ε (ii); reason: with the M of (i) and ε = Had(N) this is the printed chain
--   - reading: a fixed collection S = {|ψ_k⟩_A}_k → an overcomplete set indexed by B (Σ_k |ψ_k⟩⟨ψ_k| = 1_A, K = |B|); reason: S is the overcomplete set of (14) with footnote 2
--   - encoding: Had(N), the smallest ε ∈ [0,1] with min_{M ∈ H} ½‖N − M‖⋄ ≤ ε → sInf {ε ∈ [0,1] | ∃ Hadamard M within ε}; Hadamard = some Stinespring dilation has an entanglement-breaking complementary channel; reason: the set contains 1 for a channel; complementary channels of different dilations differ by an output isometry
--   - encoding: finite-dimensional systems and quantum channels (linear CPTP maps) → matrices indexed by finite types; channels as maps on matrices with a Kraus form; reason: same objects up to a choice of basis; a Kraus form is equivalent to linear CPTP (Choi)
--   - encoding: C(N) = lim_{n→∞} χ(N^{⊗n})/n (Eq. (7)) → capC N = sup_{n ≥ 1} χ(N^{⊗n})/n; reason: χ is superadditive, so by Fekete the limit exists and equals the supremum
--   - encoding: χ(N) = max over ensembles (Eq. (4)) → real sSup over finite ensembles of mixed states; reason: for a channel the set is nonempty, bounded by log|B| and the maximum is attained, so sup = max
--   - encoding: ‖Φ‖⋄ = max over X_{A′A} of ‖(id ⊗ Φ)X‖₁/‖X‖₁ → real sSup of the ratios over nonzero X with reference A′ = A, unhalved; reason: for a linear map the ratios are bounded and the maximum is attained
-- source:
--   F. Leditzky, E. Kaur, N. Datta, M. M. Wilde, arXiv:1709.01111v3, Corollary III.11, p. 9

import Definitions.hex_3c.hex_ca.Def_ApproxHolevo_Channels
import Definitions.hex_55.hex_82.Def_ApproxHolevo_Entropic
import Definitions.hex_5a.hex_c8.Def_ApproxHolevo_EBHadamard

set_option autoImplicit false

namespace ApproxHolevo

open Matrix MeasureTheory
open scoped ComplexOrder

/-- **Corollary III.11**, arXiv:1709.01111v3, p. 9. Let `N : A → B` be a channel, `ε = Had(N)` and
`ε_S = Had_S(N)` for a fixed overcomplete collection `S = {|ψ_k⟩_A}_k` (`K = |B|`). Then
`C(N) ≤ χ(M) + 2ε log|B| + g(ε) ≤ χ(N) + 3ε log|B| + 2g(ε) ≤ χ(N) + 3ε_S log|B| + 2g(ε_S)`,
with `M` the Hadamard channel achieving the minimum in Definition III.9; also
`C(N) ≤ χ(M_S) + 2ε_S log|B| + g(ε_S)` with `M_S ∈ H_S` achieving the minimum in (14).
Stated as: (i) the minimum of Definition III.9 is attained; (ii) the first two inequalities for
every Hadamard `M` within any `ε ∈ [0, 1]`; (iii) the third inequality; (iv) the minimum (14) is
attained; (v) the bound through `M_S` for every minimizer `M_S`. -/
theorem corollary_III_11 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : Matrix A A ℂ → Matrix B B ℂ) (hN : IsChannel N)
    (ψ : B → A → ℂ) (hψ : IsOvercomplete ψ) :
    (∃ M : Matrix A A ℂ → Matrix B B ℂ, IsHadamard M ∧
      (1 / 2 : ℝ) * dnorm (N - M) = hadParam N) ∧
    (∀ M : Matrix A A ℂ → Matrix B B ℂ, IsHadamard M →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 → (1 / 2 : ℝ) * dnorm (N - M) ≤ ε →
        capC N ≤ chi M + 2 * ε * Real.logb 2 (Fintype.card B) + g ε ∧
        chi M + 2 * ε * Real.logb 2 (Fintype.card B) + g ε ≤
          chi N + 3 * ε * Real.logb 2 (Fintype.card B) + 2 * g ε) ∧
    chi N + 3 * hadParam N * Real.logb 2 (Fintype.card B) + 2 * g (hadParam N) ≤
      chi N + 3 * hadSParam ψ N * Real.logb 2 (Fintype.card B) + 2 * g (hadSParam ψ N) ∧
    (∃ Γ : Matrix B B ℂ, IsUnitGram Γ ∧
      (1 / 2 : ℝ) * dnorm (N - hadamardMap ψ Γ) = hadSParam ψ N) ∧
    (∀ Γ : Matrix B B ℂ, IsUnitGram Γ →
      (1 / 2 : ℝ) * dnorm (N - hadamardMap ψ Γ) = hadSParam ψ N →
        capC N ≤ chi (hadamardMap ψ Γ) + 2 * hadSParam ψ N * Real.logb 2 (Fintype.card B) +
          g (hadSParam ψ N)) := by sorry

end ApproxHolevo
