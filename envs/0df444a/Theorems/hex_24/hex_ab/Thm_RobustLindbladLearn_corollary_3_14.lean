-- Prove2me | Theorems.hex_24.hex_ab.Thm_RobustLindbladLearn_corollary_3_14
-- name    : RobustLindbladLearn.corollary_3_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:19.278098+00:00
-- url     : https://prove2.me/theorems/24ab3f8c-eb41-5c8b-b212-fdc3e6a2ebf9
-- title:
--   Corollary 3.14 — algebraically decaying diagonal-extension tails: entrywise O(ε_χ) from Õ_{k,p,C}(ᾱ²ε_χ^{−2−2k/(p−k−1)}log(|Ω|/δ)) samples
-- statement:
--   Corollary 3.14 (Algebraically decaying diagonal-extension tails), arXiv:2606.23652v2, p. 26. Fix k ≥ 1. There is C (depending only on k) and, for every C₀ > 0 and p > k + 1, a constant C' (depending only on k, p, C₀) such that for every n ≥ 1, ᾱ > 0, ε_χ > 0, δ ∈ (0, 1), with C̄_p = C₀(2 + 1/(p − 1)), b_χ = ⌈max{1, (4C₀/ε_χ)^{1/p}, (2(k + 1)C̄_p/ε_χ)^{1/(p−k−1)}}⌉, every threshold τ with C₀(b_χ + 1)^{−p} < τ ≤ 2C₀(b_χ + 1)^{−p} and every supplied Ω, the supplied-candidate algorithm run with Ω is a protocol with N ≤ C ᾱ² (Σ_{ℓ=0}^k b_χ^ℓ)² ε_χ^{−2} log(2|Ω|/δ) (log(2 + ᾱ (Σ_ℓ b_χ^ℓ) |Ω|/ε_χ))^C and (for ε_χ ≤ 1, the regime of the asymptotic display) N ≤ C' ᾱ² ε_χ^{−2−2k/(p−k−1)} log(2|Ω|/δ) (log(2 + ᾱ|Ω|/ε_χ))^{C'} samples, times in [0, (4ᾱk)^{−1}] and at most C|Ω| classical operations, such that for every generator with a local-positive k-local decomposition of weighted strength at most ᾱ whose ranked diagonal-extension magnitudes satisfy a_j ≤ C₀ j^{−p} for every (S, P_S, Q_S) ∈ F°_k, if Ω = Ω_τ is its threshold support then with probability at least 1 − δ all entries of G and h have error at most 2ε_χ (O(ε_χ) read with Corollary 3.11's constant).
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: a generator admitting a local-positive k-local decomposition (5) of weighted interaction strength ≤ ᾱ → genK k D for a decomposition D (real Hamiltonian coefficients and jump coefficients on P°_e for every region |e| ≤ k) with alphaD k D ≤ ᾱ; reason: every local traceless Hermitian Hamiltonian and traceless jump operator on e has such coefficients; same instances
--   - encoding: "the protocol" with product-Pauli shots (S3, Assumption 4.4) → existence of a nonadaptive Protocol chosen from the supplied inputs only: N shots with uniformly drawn seeds, each preparing a product Pauli eigenstate, evolving under e^{tL} for one time t and measuring every qubit in a product Pauli basis, outcomes by the Born rule; success probability succProb; reason: the access model of p. 3 and Assumption 4.4; seeds cover the random product-Pauli ensembles; the protocol is fixed before L (S6)
--   - reading: Õ_k(X) sample/time bounds and "polylogarithmically many" times → ≤ C·X·(log(2 + {phi}))^C with one constant C depending only on k, fixed before all other inputs; reason: the paper hides constants depending on k and polylog factors; the polylog argument is the one the proof produces (S4)
--   - reading: log(n/δ) (resp. log(|Ω|/δ), log(1/δ)) → log(2n/δ) (resp. log(2|Ω|/δ), log(2/δ)); reason: at n = 1 and δ → 1 the printed form forces zero samples, which no protocol meets (S5)
--   - encoding: O_k(|Ω|) classical operations / postprocessing time → a straight-line unit-cost real-RAM program (+, −, ×, ÷, comparison-select) of at most C·{what} instructions computing the stated output map from the estimates (PTM estimates or local coefficient sums), with a fixed register layout; reason: declared machine model S7; the paper counts only coefficient recovery from estimates, not record processing or polynomial fitting
--   - reading: entrywise error O(ε_χ) → entrywise error at most 2ε_χ; reason: the constant that Corollary 3.11's proof gives at ε_L = ε_χ/D_Ω (error ε_χ + D_Ω ε_L)
--   - encoding: the nonincreasing rearrangement (a_j) satisfies a_j ≤ C j^{−p} → RankDecay: for every j ≥ 1 fewer than j extensions exceed C j^{−p}; reason: equivalent formulations (a_j > Cj^{−p} iff at least j values exceed Cj^{−p})
--   - reading: the second display Õ_{k,p,C}(ᾱ²ε_χ^{−2−2k/(p−k−1)}log(|Ω|/δ)) as an equality of bounds → stated for ε_χ ≤ 1; reason: the display is the small-ε_χ asymptotic (b_χ ≤ C″ε_χ^{−1/(p−k−1)} only for ε_χ ≤ 1); for ε_χ → ∞ with ᾱ ∝ ε_χ its right side tends to 0 while nonzero samples are needed; the first form covers all ε_χ
--   - encoding: "suppose the threshold support Ω_{τ_bχ} is supplied" → the protocol takes Ω as input and the guarantee assumes Ω = Ω_τ for the unknown generator; reason: same meaning
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Corollary 3.14, p. 26

import Mathlib
import Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost
import Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Corollary 3.14 (Algebraically decaying diagonal-extension tails), arXiv:2606.23652v2, p. 26.
Fix `k ≥ 1`. There is `C` (depending only on `k`) and, for every `C₀ > 0` and `p > k + 1`, a
constant `C'` (depending only on `k, p, C₀`) such that for every `n ≥ 1`, `ᾱ > 0`, `ε_χ > 0`,
`δ ∈ (0, 1)`, with `C̄_p = C₀(2 + 1/(p − 1))`,
`b_χ = ⌈max{1, (4C₀/ε_χ)^{1/p}, (2(k + 1)C̄_p/ε_χ)^{1/(p−k−1)}}⌉`, every threshold `τ` with
`C₀(b_χ + 1)^{−p} < τ ≤ 2C₀(b_χ + 1)^{−p}` and every supplied `Ω`, the supplied-candidate algorithm
run with `Ω` is a protocol with
`N ≤ C ᾱ² (Σ_{ℓ=0}^k b_χ^ℓ)² ε_χ^{−2} log(2|Ω|/δ) (log(2 + ᾱ (Σ_ℓ b_χ^ℓ) |Ω|/ε_χ))^C` and
(for `ε_χ ≤ 1`, the regime of the asymptotic display)
`N ≤ C' ᾱ² ε_χ^{−2−2k/(p−k−1)} log(2|Ω|/δ) (log(2 + ᾱ|Ω|/ε_χ))^{C'}` samples, times in
`[0, (4ᾱk)^{−1}]` and at most `C|Ω|` classical operations, such that for every generator with a
local-positive `k`-local decomposition of weighted strength at most `ᾱ` whose ranked
diagonal-extension magnitudes satisfy `a_j ≤ C₀ j^{−p}` for every `(S, P_S, Q_S) ∈ F°_k`, if
`Ω = Ω_τ` is its threshold support then with probability at least `1 − δ` all entries of `G` and
`h` have error at most `2ε_χ` (`O(ε_χ)` read with Corollary 3.11's constant). -/
theorem corollary_3_14 (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (C0 p : ℝ), 0 < C0 → (k : ℝ) + 1 < p → ∃ C' : ℝ, 0 < C' ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ abar εχ δ : ℝ, 0 < abar → 0 < εχ → 0 < δ → δ < 1 →
        let bχ : ℕ := ⌈max (max 1 ((4 * C0 / εχ) ^ (1 / p)))
          ((2 * (k + 1) * (C0 * (2 + 1 / (p - 1))) / εχ) ^ (1 / (p - k - 1)))⌉₊
        ∀ τ : ℝ, C0 * ((bχ : ℝ) + 1) ^ (-p) < τ → τ ≤ 2 * C0 * ((bχ : ℝ) + 1) ^ (-p) →
        ∀ Ω : Finset (Pauli n × Pauli n), Ω ⊆ Iok n k →
        ∃ P : Protocol n (CoeffArray n),
          P.TimesIn (4 * abar * k)⁻¹ ∧
          (P.N : ℝ) ≤ C * abar ^ 2 * ((∑ ℓ ∈ Finset.range (k + 1), (bχ : ℝ) ^ ℓ)) ^ 2 / εχ ^ 2 *
            Real.log (2 * Ω.card / δ) *
            (Real.log (2 + abar * (∑ ℓ ∈ Finset.range (k + 1), (bχ : ℝ) ^ ℓ) * Ω.card / εχ)) ^ C ∧
          (εχ ≤ 1 → (P.N : ℝ) ≤ C' * abar ^ 2 * εχ ^ (-2 - 2 * (k : ℝ) / (p - k - 1)) *
            Real.log (2 * Ω.card / δ) * (Real.log (2 + abar * Ω.card / εχ)) ^ C') ∧
          (∃ yest : P.Record → Arr n, (∀ ρ, P.output ρ = extract (candRec k Ω (yest ρ))) ∧
            SLPComputes (fun _ : Arr n => True) (encPTM k) decCoeff (CoeffAgree k)
              (fun Lh => extract (candRec k Ω Lh)) (C * Ω.card)) ∧
          ∀ D : Decomp n, alphaD k D ≤ abar → RankDecay k C0 p (chi (genK k D)) →
            Ω = OmegaT k (chi (genK k D)) τ →
            1 - δ ≤ succProb P (genK k D) (fun o => CoeffClose k (2 * εχ) o (coeffs (genK k D))) := by sorry

end RobustLindbladLearn
