-- Prove2me | Theorems.hex_17.hex_09.Thm_SampMinEnt_lemma_6_20
-- name    : SampMinEnt.lemma_6_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:26.213478+00:00
-- url     : https://prove2.me/theorems/170953d8-2625-53fe-9a37-dc500f7f4d3c
-- title:
--   Lemma 6.20, p. 40 — $\Pr_S\big[\frac{h^{2\sqrt\delta}_{\min}(X_S|E)}{|S|\log|X|}\ge\frac{h_{\min}(X^n|E)}{n\log|X|}-c\big]\ge1-\varepsilon$
-- statement:
--   Let $\rho_{X^nE}$ be a state classical on $X^n$, $|X|\ge2$, and $P_S$ an $(n,\xi,\delta,\varepsilon)$-parallel sampler supported on subsets of size $r\ge1$ ($\xi\in[0,1]$, $\delta\ge0$). Then for every $m\ge1$
--   $$\Pr_S\Big[\frac{h^{2\sqrt\delta}_{\min}(X_S|E)_\rho}{|S|\log|X|}\ge\frac{h_{\min}(X^n|E)_\rho}{n\log|X|}-c\Big]\ge1-\varepsilon,\qquad c=\xi+\frac1m+\frac{2n\log m}{|S|\log|X|}\quad(64),$$
--   and (64) also holds with $c=\xi+2\kappa\log\frac1\kappa$ when $\kappa=\frac n{|S|\log|X|}\le0.15$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - encoding: P_S completely supported on subsets of the same size (Definition 2.1), |S| entering as a number → a fixed size r ≥ 1 as a parameter of the sampler predicate, |S| written r; reason: Definition 2.1's convention; r ≥ 1 makes 1/|S| and κ finite
--   - encoding: ξ ∈ [0,1] in Definition 6.14 (and Lemma 2.2) → hypothesis ξ ∈ [0,1]; reason: the domain of the sampler parameter
--   - encoding: log|X| as a divisor → hypothesis 2 ≤ |X|; reason: log|X| > 0 exactly when |X| ≥ 2; Lean's x/0 = 0 would otherwise change the claim
--   - encoding: δ a parallel-sampler threshold → hypothesis δ ≥ 0; reason: the parameter domain; √δ enters the statement
--   - encoding: m ∈ ℕ → 1 ≤ m; reason: 1/m is undefined at m = 0
--   - encoding: rates h/(|S| log|X|), h/(n log|X|) → products with the reciprocals of the positive reals r log|X|, n log|X| in EReal; reason: +∞ stays +∞; same instances
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma 6.20, p. 40 (PDF 40)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy
import Definitions.hex_1a.hex_59.Def_SampMinEnt_Samplers
import Definitions.hex_15.hex_25.Def_SampMinEnt_Blocks

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Lemma 6.20, p. 40: "Consider a quantum state of the form ρ_{X^nE}
where X^n = (X_1, …, X_n) on X^n is classical. Let P_S be a probability distribution over subsets of
[n] which is a (n, ξ, δ, ε)-parallel sampler. Then
Pr_S[h^{2√δ}_min(X_S|E)_ρ/(|S| log|X|) ≥ h_min(X^n|E)_ρ/(n log|X|) − c] ≥ 1 − ε where (64)
c = ξ + 1/m + 2n log m/(|S| log|X|) for any m ∈ ℕ. In particular, inequality (64) is true for the
choice c = ξ + 2κ log 1/κ if κ = n/(|S| log|X|) ≤ 0.15."
Fixed subset size `|S| = r ≥ 1`, `|X| ≥ 2`, `m ≥ 1`, `ξ ∈ [0, 1]`, `δ ≥ 0`; rates are products with
the reciprocal of the positive real `|S| log|X|`, resp. `n log|X|`.
-/

namespace SampMinEnt

/-- Lemma 6.20, both parts. -/
theorem lemma_6_20 {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] {n : ℕ}
    (hX : 2 ≤ Fintype.card X) (ρ : Matrix ((Fin n → X) × E) ((Fin n → X) × E) ℂ)
    (hρ : IsDensity ρ) (hcl : IsClassicalOn ρ) (r : ℕ) (hr : 1 ≤ r) (ξ δ ε : ℝ)
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) (P : Finset (Fin n) → ℝ)
    (hP : IsParallelSampler n r ξ δ ε P) :
    let ev : ℝ → Finset (Fin n) → Prop := fun c S =>
      hmin ρ * (((n * Real.logb 2 (Fintype.card X))⁻¹ : ℝ) : EReal) - (c : EReal) ≤
        hminSmooth (2 * Real.sqrt δ) (margXE S ρ) *
          (((r * Real.logb 2 (Fintype.card X))⁻¹ : ℝ) : EReal)
    let κ : ℝ := n / (r * Real.logb 2 (Fintype.card X))
    (∀ m : ℕ, 1 ≤ m →
      1 - ε ≤ prob P (ev (ξ + 1 / m + 2 * n * Real.logb 2 m / (r * Real.logb 2 (Fintype.card X))))) ∧
    (κ ≤ 0.15 → 1 - ε ≤ prob P (ev (ξ + 2 * κ * Real.logb 2 (1 / κ)))) := by sorry

end SampMinEnt
