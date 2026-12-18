-- Prove2me | Theorems.hex_15.hex_32.Thm_HamSimOptLB_lemma_9
-- name    : HamSimOptLB.lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:42:38.444246+00:00
-- url     : https://prove2.me/theorems/153214e2-8fa0-50f6-815c-4ba6e518fa95
-- title:
--   Lemma 9 (corrected: 'as in Theorem 8' read as Lemma 8) — query head bound $Q+c_{h,1}\ge c_{h,2}K^*-c_{h,3}\lambda_{K^*}^2/\epsilon$
-- statement:
--   There are absolute constants $\epsilon_0>0$ and $c_{h,1},c_{h,2},c_{h,3}>0$ such that the following holds for every $L$, every $\pi/2\ge a_1\ge\dots\ge a_L>0$, every $\epsilon\in(0,\epsilon_0)$ and every $K^*\in\operatorname{argmin}_{0\le K\le L}(K+\lambda_K^2/\epsilon)$. Let $U_s=e^{-iH_s}$ be unit-time evolution under $H_s=\sum_{j=1}^Ls_ja_j|1\rangle\langle1|_j$ and $P$ the distribution of Eq. (D2) (as in Lemma 8). If a randomized adaptive algorithm with classical oracle access to $O_s(j)=s_j$ makes at most $Q$ queries and its output channel $\mathcal E_s$ satisfies $\tfrac12\mathbb E_{s\sim P}\|\mathcal U_s(\rho)-\mathcal E_s(\rho)\|_1\le\epsilon$ for all density matrices $\rho$, then
--   $$Q+c_{h,1}\ge c_{h,2}K^*-c_{h,3}\frac{\lambda_{K^*}^2}{\epsilon}.\tag{D21}$$
--
--   Differences from the source:
--   - correction: 'Define P and K* as in Theorem 8' (the paper has no Theorem 8) → P = signDist a ϵ Kstar (Eq. (D2)) and Kstar any minimiser, as in Lemma 8; reason: typo: the paper's numbering has Lemma 8 (p. 17) defining P and K* via (D2); p. 17 itself says 'in Theorem 8 and Theorem 9 we will define … K* … and the distribution P', and Lemma 4 is likewise called 'Theorem 4' on p. 16; no case is excluded
--   - reading: 'must make Q queries … for Q satisfying' / 'making Q classical queries' → Q bounds the number of queries on every run (MakesAtMost Q); reason: Definition B.5: 'After at most Q oracle calls'; the bound is on the query depth, not an expectation
--   - generalization: π/2 ≥ a_1 ≥ … ≥ a_L > 0 (implicitly L ≥ 1) → IsHardCoeff a for every L : ℕ, L = 0 included; reason: at L = 0 the Hamiltonian is 0, λ = 0, K* = 0 and the bound is trivially true; for L ≥ 1 it is the printed statement
--   - encoding: π/2 ≥ a_1 ≥ a_2 ≥ … ≥ a_L > 0 → IsHardCoeff a: Antitone a, ∀ i, 0 < a i, ∀ i, a i ≤ π/2; reason: for an antitone vector a_1 ≤ π/2 is equivalent to every a_i ≤ π/2
--   - encoding: ϵ ∈ (0, ϵ0) for a sufficiently small constant ϵ0 > 0 → ∃ ϵ₀ > 0 quantified before L and a, hypotheses 0 < ϵ and ϵ < ϵ₀; reason: the paper's constants are absolute (ϵ0 = 10^−5 in the proofs)
--   - encoding: P defined in eq. (D2); ½ E_{s∼P} ‖U_s(ρ) − E_s(ρ)‖₁ ≤ ϵ; E_s the algorithm's output channel → Σ_s signDist a ϵ Kstar s · traceDist (U_s ρ U_s†) (alg.output (signOracle s) ρ) ≤ ϵ, the output averaged over the internal randomness inside the norm; reason: E_s = E_{r|s}[E_r] as the proofs (D17), (D23) use it; (D2)'s convention η = 1/2 at λ_{K*} = 0 is built into signBias
--   - encoding: an algorithm with classical oracle access, randomized and adaptive, outputting a channel after at most Q calls (Definition B.5) → QueryAlgorithm: a finitely supported distribution over decision trees with Kraus-channel leaves; MakesAtMost Q bounds every root-to-leaf path; output = Σ_r p_r (leaf channel reached); reason: the paper's internal randomness is a finite mixture as in Appendix C; infinite mixtures are approximated by finite ones within any δ and the bound is continuous in ϵ; every CPTP map has a finite Kraus form
--   - encoding: L qubits; U_s = time evolution for unit time under H_s = Σ_j s_j a_j |1⟩⟨1|_j; s ∈ {±1}^L → labels Fin L; U1q a s = e^{−i H1q a s}; s : Fin L → ℤˣ; reason: Lean convention; same operator
--   - encoding: ½‖X − Y‖₁ for all density matrices ρ of the system → SparseHamSim.traceDist (½ · sum of singular values) for all ρ with IsDensity ρ (PSD, trace 1); reason: Lean convention; same quantity
--   - encoding: K* ∈ argmin_{0≤K≤L}(K + λ_K²/ϵ) → IsSplitArgmin a ϵ Kstar (Kstar ≤ L and minimal among K ≤ L); reason: same set; every minimiser is quantified
--   - encoding: 1-based coefficients a_1, …, a_L and λ_K = Σ_{j>K} a_j → a : Fin L → ℝ (0-based, a_j = a ⟨j−1, _⟩), tailMass a K = Σ over 0-based i ≥ K; reason: Lean convention; same values
-- source:
--   A. Zlokapa, R. R. Allen, A. W. Harrow, Optimal Lower Bounds for Hamiltonian Simulation, arXiv:2607.19852v1, Lemma 9, p. 19

import Mathlib
import Definitions.hex_32.hex_58.Def_SparseHamSim_TraceDist
import Definitions.hex_21.hex_d7.Def_HamSimOptLB_QueryModel
import Definitions.hex_23.hex_c8.Def_HamSimOptLB_QueryInstances
import Definitions.hex_d3.hex_8f.Def_HamSimOptLB_SignDistribution

namespace HamSimOptLB

open SparseHamSim

/-- **Lemma 9** (Query complexity head lower bound; arXiv:2607.19852v1, Lemma 9, p. 19; the
statement's "as in Theorem 8" is Lemma 8). There are absolute constants `ϵ₀ > 0` and
`c_{h,1}, c_{h,2}, c_{h,3} > 0` such that: for every `L`, every `π/2 ≥ a_1 ≥ ⋯ ≥ a_L > 0`, every
`ϵ ∈ (0, ϵ₀)` and every `K* ∈ argmin_{0≤K≤L}(K + λ_K²/ϵ)`, with `P` the distribution of Eq. (D2),
if a randomized adaptive algorithm with classical access to `O_s(j) = s_j` makes at most `Q`
queries and its output channel `E_s` satisfies `½ E_{s∼P} ‖U_s(ρ) − E_s(ρ)‖₁ ≤ ϵ` for every
density matrix `ρ` (`U_s = e^{−iH_s}`, `H_s = ∑_j s_j a_j |1⟩⟨1|_j`), then
`Q + c_{h,1} ≥ c_{h,2} K* − c_{h,3} λ_{K*}²/ϵ` (Eq. (D21)). -/
theorem lemma_9 :
    ∃ ϵ₀ > (0 : ℝ), ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ),
      ∀ (L : ℕ) (a : Fin L → ℝ), IsHardCoeff a →
      ∀ ϵ : ℝ, 0 < ϵ → ϵ < ϵ₀ → ∀ Kstar : ℕ, IsSplitArgmin a ϵ Kstar →
      ∀ (Q : ℕ) (alg : QueryAlgorithm (Fin L) ℤˣ (Fin L)), alg.MakesAtMost Q →
      (∀ ρ : Op (Fin L), IsDensity ρ →
        ∑ s : Fin L → ℤˣ, signDist a ϵ Kstar s *
          traceDist (conjBy (U1q a s) ρ) (alg.output (signOracle s) ρ) ≤ ϵ) →
      c₂ * (Kstar : ℝ) - c₃ * tailMass a Kstar ^ 2 / ϵ ≤ (Q : ℝ) + c₁ := by sorry

end HamSimOptLB
