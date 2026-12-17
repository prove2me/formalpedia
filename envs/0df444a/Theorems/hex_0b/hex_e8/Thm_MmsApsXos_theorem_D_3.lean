-- Prove2me | Theorems.hex_0b.hex_e8.Thm_MmsApsXos_theorem_D_3
-- name    : MmsApsXos.theorem_D_3
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:31:01.972485+00:00
-- url     : https://prove2.me/theorems/0be8e4b7-4ffa-555c-a7a8-61b1aeed4b9b
-- title:
--   Algorithm 6 keeps the active U2 agents' average value ≥ γ̂ − τ (corrected: γ̂ kept in its domain γ̂ − τ > α)
-- statement:
--   In the setting of Section D.4 (case 4 at $\alpha\in[3/11,\rho)$, $n_0=|U_2|-|W_2|$, $\varepsilon_0=n_0/|U_2|$, $\tau=\varepsilon_0/(1-2\varepsilon_0)$, $U_2$'s normal-form APS-partitions of $W_3$ with entitlement $1/n_0$, and starting filtrations whose average value over $U_2$ is at least $1-\frac{16(\rho+\alpha)\varepsilon_4}{3(1-\varepsilon_4)(\rho-\alpha)}$), for every iteration $k\in[n_0]$ of every run of Algorithm 6, $\frac1{|A_k|}\sum_{j\in A_k}\hat\beta^k_j\ge\hat\gamma^k_{n_0}-\tau$, provided $\hat\gamma^{k'}_{n_0}-\tau>\alpha$ for every $k'<k$ (the process stays in its domain before iteration $k$).
--
--   Differences from the source:
--   - reading: ρ satisfying 2(12ρ−3)ln(3ρ) = (1−3ρ)(3 ln 3 − 4) → the same equation together with ρ < 1/3; reason: the equation also has the degenerate root ρ = 1/3 (both sides vanish); the paper means the root ρ ≈ 0.2767738 (p. 4; Theorem B.1's α*, whose defining fraction excludes 1/3)
--   - reading: case 4 of Lemma D.1 with ε'₄ ≤ 1/240, the matching M1 allocated, APS-partitions of the residual instance and those of Claim D.2 → hypotheses: case 4 of the big-item graph at α with 0 < ε'₄ ≤ 1/240; U3's normal-form APS-partitions of W2 ∪ W3 (entitlement 1/n4) and U2's of W3 (entitlement 1/(|U2|−|W2|)); reason: the standing setup of Section D.3 (p. 57, Claim D.2) written as explicit hypotheses
--   - generalization: Algorithm 6's input: the filtered partitions left by Algorithm 5 (with Corollary D.1's average property) → any filtrations F0 j S ⊆ S with Corollary D.1's average property; reason: the output of Algorithm 5 is such a filtration, so the source's case is included; the proof uses only the average property
--   - correction: for every iteration k ∈ [n0], with no domain restriction on γ̂ (Definition D.1) → the hypothesis α < γ̂^{k'} − τ for every k' < k; reason: false as printed: α = 3/11, ρ = ρ* ≈ 0.27677, |U2| = 10^4, |W2| = |U2| − 2 (n0 = 2), U1 = U3 = ∅, ε'₄ ≈ 1.674·10⁻⁵ chosen so that γ̂^1 − τ = α − 10⁻³ give γ̂^2 − τ ≈ 49.7 > 1 ≥ the average remaining value after any first iteration (DISPROOF.md §5); the proof's step bound p̂ ≤ 4α/(3(γ̂ − τ − α)n0) (p. 63) needs γ̂ − τ > α, the domain γ − ε > α of the paper's other processes (Definitions C.2/C.3/E.1/F.1), and the paper applies D.3 only where it shows γ̂ ≥ α + τ (p. 63); excluded: iterations after the process has left that domain
--   - encoding: ε0 the smallest constant with n0 ≤ ε0|U2| → ε0 = n0/|U2|, τ = ε0/(1 − 2ε0); reason: the smallest such constant
--   - reading: an APS partition satisfying Lemma A.2 (v(S) = v_S(S) for a linear v_S on S) → normal-form APS-partition with v additive on the subsets of each support set; reason: the proofs use exactly this ("v_j acts like an additive function on all S_j", p. 37; Lemma A.4, p. 23)
--   - encoding: Algorithm 6 with unspecified ties and sub-bundles → every run (IsAlg6Run) of k − 1 iterations; reason: the paper's statement is about whichever run the algorithm makes
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem D.3, p. 62

import Mathlib
import Definitions.hex_b4.hex_55.Def_MmsApsXos_Algorithm6
import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes
import Definitions.hex_65.hex_33.Def_MmsApsXos_Bipartite

namespace MmsApsXos

/-- **Theorem D.3** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem D.3,
p. 62). For every iteration `k ∈ [n0]` of Algorithm 6,
`(1/|A_k|) ∑_{j ∈ A_k} β̂^k_j ≥ γ̂^k_{n0} − τ`.

**Formalization Note.** Setting of Section D.4 (pp. 61–62): case 4 of Lemma 2.1 for the
big-item graph at `α ∈ [3/11, ρ)` with `0 < ε'₄ ≤ 1/240`, `ε₄ = 60ε'₄`; `n0 = |U2| − |W2|`,
`ε0 = n0/|U2|` (the smallest constant with `n0 ≤ ε0|U2|`), `τ = ε0/(1 − 2ε0)` (Definition D.1);
each `j ∈ U2` has the normal-form APS-partition `Ŝ_j` of `W3` with entitlement `1/n0`
(Claim D.2); Algorithm 6 starts from filtrations `F0 j S ⊆ S` with the average value guaranteed
by Corollary D.1(2). The statement is for every run of `k − 1` iterations (state `As (k−1)`,
`Fs (k−1)` at the beginning of iteration `k`). **Corrected:** the statement is restricted to
iterations before which the process stays in its domain, `γ̂^{k'} − τ > α` for `k' < k` (the
domain `γ − ε > α` of the other processes, Definitions C.2/C.3/E.1/F.1, which the proof's step
bound `p̂ ≤ 4α/(3(γ̂ − τ − α)n0)` needs). As printed the claim fails: when `γ̂^1 − τ` is just
below `α` the step factor `1 + 4α/(3(α − γ̂^1 + τ)n0)` makes `γ̂^2 − τ > 1`, above any average
remaining value (see DISPROOF.md). `γ̂` is `gammaHat`.
`ρ < 1/3` selects the root `≈ 0.2767738` (p. 4). -/
theorem theorem_D_3 (ρ : ℝ)
    (hρ : 2 * (12 * ρ - 3) * Real.log (3 * ρ) = (1 - 3 * ρ) * (3 * Real.log 3 - 4))
    (hρ3 : ρ < 1 / 3) (α : ℝ) (hα : 3 / 11 ≤ α) (hαρ : α < ρ) {n m : ℕ}
    (v : Fin n → Finset (Fin m) → ℝ) (hv : ∀ i, DSICHardRev.IsXOS (v i)) (ε' : ℝ)
    (hε'0 : 0 < ε') (hε' : ε' ≤ 1 / 240) (U1 U2 U3 : Finset (Fin n))
    (W1 W2 W3 : Finset (Fin m)) (hcase : IsCase4 (bigItemGraph v α) ε' U1 U2 U3 W1 W2 W3)
    (n0 : ℕ) (hn0 : (n0 : ℝ) = (U2.card : ℝ) - (W2.card : ℝ)) (τ : ℝ)
    (hτ : τ = ((n0 : ℝ) / U2.card) / (1 - 2 * ((n0 : ℝ) / U2.card)))
    (lam : Fin n → Finset (Fin m) → ℝ)
    (hlam : ∀ j ∈ U2, IsNormalAPSPartition W3 (v j) (1 / (n0 : ℝ)) (lam j))
    (F0 : Fin n → Finset (Fin m) → Finset (Fin m)) (hF0 : ∀ j ∈ U2, ∀ S, F0 j S ⊆ S)
    (havg : 1 - 16 * (ρ + α) * (60 * ε') / (3 * (1 - 60 * ε') * (ρ - α)) ≤
      1 / (U2.card : ℝ) * ∑ j ∈ U2, remVal (v j) (lam j) (F0 j))
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n0) (As : ℕ → Finset (Fin n))
    (Fs : ℕ → Fin n → Finset (Fin m) → Finset (Fin m))
    (hrun : IsAlg6Run v lam α U2 F0 (k - 1) As Fs)
    (hdom : ∀ k' ∈ Finset.Ico 1 k, α < gammaHat α ρ (60 * ε') τ n0 k' - τ) :
    gammaHat α ρ (60 * ε') τ n0 k - τ ≤
      1 / ((As (k - 1)).card : ℝ) * ∑ j ∈ As (k - 1), remVal (v j) (lam j) (Fs (k - 1) j) := by sorry

end MmsApsXos
