-- Prove2me | Theorems.hex_0c.hex_6d.Thm_SampMinEnt_theorem_6_18
-- name    : SampMinEnt.theorem_6_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:08.215034+00:00
-- url     : https://prove2.me/theorems/0c6d4ee3-7ec0-5f98-81e7-cf1bb77b5b00
-- title:
--   Theorem 6.18, p. 39 — parallel samplers: $R^{2\sqrt\delta+\varepsilon+2\theta+\tau}_{\min}(X_S|SE)\ge R^\tau_{\min}(X^n|E)-\Delta$
-- statement:
--   Let $\rho_{X^nE}$ be a state classical on $X^n$, $|X|\ge2$, and $S$ independent of $X^nE$ with distribution an $(n,\xi,\delta,\varepsilon)$-parallel sampler supported on subsets of size $r\ge1$ ($\xi\in[0,1]$, $\delta\ge0$), with $\kappa=\frac n{|S|\log|X|}\le0.15$. Then for all $\theta>0$ and $\tau\ge0$
--   $$R^{2\sqrt\delta+\varepsilon+2\theta+\tau}_{\min}(X_S|SE)_\rho\ge R^\tau_{\min}(X^n|E)_\rho-\Delta,\qquad\Delta=\xi+\frac{2\log\frac1\theta}{n\log|X|}+2\kappa\log\frac1\kappa.$$
--   Here $\rho_{X_SSE}=\sum_sP_S(s)|s\rangle\langle s|\otimes\rho_{X_sE}$, $X_S\in X^{|S|}$, and the rates divide by $H_0(X_S)=|S|\log|X|$ and $H_0(X^n)=n\log|X|$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - encoding: P_S completely supported on subsets of the same size (Definition 2.1), |S| entering as a number → a fixed size r ≥ 1 as a parameter of the sampler predicate, |S| written r; reason: Definition 2.1's convention; r ≥ 1 makes 1/|S| and κ finite
--   - encoding: ξ ∈ [0,1] in Definition 6.14 (and Lemma 2.2) → hypothesis ξ ∈ [0,1]; reason: the domain of the sampler parameter
--   - encoding: log|X| as a divisor → hypothesis 2 ≤ |X|; reason: log|X| > 0 exactly when |X| ≥ 2; Lean's x/0 = 0 would otherwise change the claim
--   - encoding: for all θ, τ ≥ 0 → θ > 0, τ ≥ 0; reason: at θ = 0, ∆ = +∞ and the claim is empty; Lean's log(1/0) = 0 would make it a different claim
--   - encoding: δ a parallel-sampler threshold → hypothesis δ ≥ 0; reason: the parameter domain; √δ enters the statement
--   - encoding: S independent of X^nE → the state ρ_{X_S S E} = Σ_s P_S(s)|s⟩⟨s| ⊗ ρ_{X_s E} (sampledState); reason: the joint state of an independent subset
--   - encoding: X_S, the concatenation of the blocks → X^r indexed by Fin r, blocks in increasing order of i ∈ S; reason: one register for all subsets of size r
--   - encoding: R^ε_min = H^ε_min/H_0(A) → H^ε_min · (H_0(A))⁻¹ in EReal with H_0(A) = log card A; reason: +∞ stays +∞; same instances
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Theorem 6.18, p. 39 (PDF 39)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy
import Definitions.hex_1a.hex_59.Def_SampMinEnt_Samplers
import Definitions.hex_15.hex_25.Def_SampMinEnt_Blocks

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Theorem 6.18, p. 39: "Let ρ_{X^nE} be a quantum state where
X^n = (X_1, …, X_n) on X^n is classical. Let S be a random variable over subsets of [n] which is
independent of X^nE and a (n, ξ, δ, ε)-parallel sampler. Assume that κ = n/(|S| log|X|) ≤ 0.15. Then
R^{2√δ+ε+2θ+τ}_min(X_S|SE)_ρ ≥ R^τ_min(X^n|E)_ρ − ∆ where ∆ = ξ + 2 log(1/θ)/(n log|X|) +
2κ log 1/κ, for all θ, τ ≥ 0."
`ρ_{X_S S E} = Σ_s P_S(s)|s⟩⟨s| ⊗ ρ_{X_s E}` (`sampledState`), `X_S ∈ X^{|S|}` the concatenated blocks;
the rates divide by `H_0(X_S) = |S| log|X|` and `H_0(X^n) = n log|X|` (8). Fixed size `|S| = r ≥ 1`,
`|X| ≥ 2` (κ finite); `θ > 0` (at θ = 0, ∆ = +∞ and the claim is empty); `ξ ∈ [0, 1]`, `δ ≥ 0`
(Definition 6.14).
-/

namespace SampMinEnt

/-- Theorem 6.18: parallel samplers preserve the smooth min-entropy rate relative to quantum
side information. -/
theorem theorem_6_18 {X E : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] {n : ℕ}
    (hX : 2 ≤ Fintype.card X) (ρ : Matrix ((Fin n → X) × E) ((Fin n → X) × E) ℂ)
    (hρ : IsDensity ρ) (hcl : IsClassicalOn ρ) (r : ℕ) (hr : 1 ≤ r) (ξ δ ε : ℝ)
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) (P : Finset (Fin n) → ℝ)
    (hP : IsParallelSampler n r ξ δ ε P)
    (hκ : (n : ℝ) / (r * Real.logb 2 (Fintype.card X)) ≤ 0.15) (θ τ : ℝ) (hθ : 0 < θ)
    (hτ : 0 ≤ τ) :
    let κ : ℝ := n / (r * Real.logb 2 (Fintype.card X))
    let Δ : ℝ := ξ + 2 * Real.logb 2 (1 / θ) / (n * Real.logb 2 (Fintype.card X)) +
      2 * κ * Real.logb 2 (1 / κ)
    Rmin τ ρ - (Δ : EReal) ≤ Rmin (2 * Real.sqrt δ + ε + 2 * θ + τ) (sampledState P r ρ) := by sorry

end SampMinEnt
