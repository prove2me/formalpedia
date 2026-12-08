-- Prove2me | Theorems.hex_23.hex_06.Thm_SampMinEnt_theorem_6_16
-- name    : SampMinEnt.theorem_6_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:25:09.808613+00:00
-- url     : https://prove2.me/theorems/23069548-80b6-5e2e-93c4-e7a689a1eb0e
-- title:
--   Theorem 6.16, p. 38 — sampling: $\Pr_S[\omega(\Gamma(\lambda,S))\ge1-\delta]\ge1-\varepsilon$ for every $\omega$ on $[m]^n$ and every $(n,\xi,\delta,\varepsilon)$-parallel sampler
-- statement:
--   Setting of Section 6: $|\Psi\rangle$ a unit vector on $X^nER$ purifying $\rho_{X^nE}$, $\rho_{X^nE}$ classical on $X^n$, $\sigma_E\ge0$ with $\operatorname{supp}\rho_E\subseteq\operatorname{supp}\sigma_E$, $m\ge1$, and the split states of Definition 6.1. Let $|X|\ge2$, $\omega$ any probability distribution on $[m]^n$, and $P_S$ an $(n,\xi,\delta,\varepsilon)$-parallel sampler supported on subsets of size $r\ge1$, $\xi\in[0,1]$. Then $\Pr_S[\omega(\Gamma(\lambda,S))\ge1-\delta]\ge1-\varepsilon$ for
--   $$\lambda=\frac{H(X_{>0}|E)_{\rho/\sigma}}{n\log|X|}+\frac{n-|S|}{|S|\,n\log|X|}H(\emptyset|E)_{\rho/\sigma}-\Big(\frac1m+\xi\Big),$$
--   where $\Gamma(\lambda,S)$ is the set of $\alpha^n$ with $H(\emptyset|E)_{\rho^{\alpha^n}/\sigma}+\sum_{j\in S}H(X_j|X_{>j}E)_{\rho^{\alpha^j}}\ge\lambda|S|\log|X|$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - encoding: a cq state ρ_{X^nE} with purification |Ψ_{X^nER}⟩ and σ_E ≥ 0 (p. 27) → a unit vector Ψ on ((Fin n → X) × E) × R (R any finite system) with tr_R|Ψ⟩⟨Ψ| classical on X^n, σ ≥ 0, supp ρ_E ⊆ supp σ_E (footnote 14), m ≥ 1 (Section6Setting); reason: the standing assumptions of Section 6; the purifying system is any finite type
--   - encoding: P_S completely supported on subsets of the same size (Definition 2.1), |S| entering as a number → a fixed size r ≥ 1 as a parameter of the sampler predicate, |S| written r; reason: Definition 2.1's convention; r ≥ 1 makes 1/|S| and κ finite
--   - encoding: ξ ∈ [0,1] in Definition 6.14 (and Lemma 2.2) → hypothesis ξ ∈ [0,1]; reason: the domain of the sampler parameter
--   - encoding: log|X| as a divisor → hypothesis 2 ≤ |X|; reason: log|X| > 0 exactly when |X| ≥ 2; Lean's x/0 = 0 would otherwise change the claim
--   - reading: Γ(λ, S) 'as in Definition 6.8' (which asks λ > 0) → Γ(λ, S) by the displayed inequality for every real λ; reason: Theorem 6.16 itself spells Γ(λ, S) out by that inequality ('i.e.'), and its λ can be ≤ 0
--   - encoding: the real entropies H(X_{>0}|E)_{ρ/σ} and H(∅|E)_{ρ/σ} in λ → reals hXn, hE with EReal equalities to these entropies; reason: both are finite (ρ ≠ 0, supp ρ_E ⊆ supp σ_E); passing them as reals avoids a toReal junk value
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Theorem 6.16, p. 38 (PDF 38)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy
import Definitions.hex_1a.hex_59.Def_SampMinEnt_Samplers
import Definitions.hex_15.hex_25.Def_SampMinEnt_Blocks
import Definitions.hex_99.hex_49.Def_SampMinEnt_Splitting
import Definitions.hex_03.hex_06.Def_SampMinEnt_SplitStates

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Theorem 6.16 ("Sampling"), p. 38: "Let ω be an arbitrary
probability distribution on [m]^n. Let P_S be a probability distribution over subsets of [n] which
is a (n, ξ, δ, ε)-parallel sampler. Then Pr_S[ω(Γ(λ, S)) ≥ 1 − δ] ≥ 1 − ε for
λ := H(X_{>0}|E)_{ρ/σ}/(n log|X|) + (n − |S|)/(|S| n log|X|) · H(∅|E)_{ρ/σ} − (1/m + ξ), where
Γ(λ, S) is the set of λ-good paths as in Definition 6.8, i.e., the set of α^n ∈ [m]^n with
H(∅|E)_{ρ^{α^n}/σ} + Σ_{j∈S} H(X_j|X_{>j}E)_{ρ^{α^j}} ≥ λ|S| log|X|."
The sampler is supported on subsets of one size `r = |S| ≥ 1` (Definition 2.1); `ξ ∈ [0, 1]`
(Definition 6.14). The two entropies in λ are finite (ρ ≠ 0, supp ρ_E ⊆ supp σ_E); they are passed
as the reals `hX`, `hE`.
-/

namespace SampMinEnt

/-- Theorem 6.16 for the split states of Definition 6.1 and every `(n, ξ, δ, ε)`-parallel sampler
of fixed size `r`. -/
theorem theorem_6_16 {X E R : Type} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype R] [DecidableEq R] {n : ℕ} (Ψ : ((Fin n → X) × E) × R → ℂ) (σ : Matrix E E ℂ)
    (m : ℕ) (hset : Section6Setting Ψ σ m) (hX : 2 ≤ Fintype.card X) (ω : (Fin n → Fin m) → ℝ)
    (hω : IsProbDist ω) (r : ℕ) (hr : 1 ≤ r) (ξ δ ε : ℝ) (hξ : ξ ∈ Set.Icc (0 : ℝ) 1)
    (P : Finset (Fin n) → ℝ) (hP : IsParallelSampler n r ξ δ ε P)
    (hXn hE : ℝ) (hhXn : entXE Finset.univ (stateXE Ψ) σ = (hXn : EReal))
    (hhE : entEmptyE (stateXE Ψ) σ = (hE : EReal)) :
    let lam : ℝ := hXn / (n * Real.logb 2 (Fintype.card X)) +
      ((n : ℝ) - r) / (r * n * Real.logb 2 (Fintype.card X)) * hE - (1 / m + ξ)
    1 - ε ≤ prob P (fun S => 1 - δ ≤ ∑ α ∈ goodPaths Ψ σ m lam S, ω α) := by sorry

end SampMinEnt
