-- Prove2me | Theorems.hex_12.hex_8e.Thm_RobustLindbladLearn_theorem_8_3
-- name    : RobustLindbladLearn.theorem_8_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:54.572099+00:00
-- url     : https://prove2.me/theorems/128ec4b9-5c37-5947-8b09-e190ef4f0301
-- title:
--   Theorem 8.3 — learning local verification parameters: |Tr[Oe^{tL}ρ₀] − Tr[Oe^{tL̂_{B_in}}ρ_{0,B_in}]| ≤ ε‖O‖_∞ from Õ_k(ᾱ²t²b²d_out²ε^{−2}log(1/δ)) samples
-- statement:
--   Theorem 8.3 (Learning local verification parameters), arXiv:2606.23652v2, p. 46. Fix k ≥ 1, q ≥ 1 and a finite range r₀ > 0. There is C (depending only on k, q, r₀) such that: (i) for every n, metric on [n], observable O (Hermitian) supported on a nonempty region A with |A| ≤ q, product input ρ₀ = ⊗_j σ_j, t > 0, ε, δ ∈ (0, 1), supplied ᾱ > 0 and radii R_in ≥ 0, R_out ≥ R_in + r₀ (B_in = B_{R_in}(A), b = |B_in|, B_out = B_{R_out}(A), m = |B_out|, d_out as in (59)), there is a nonadaptive product-Pauli protocol with times in [0, (4ᾱk)^{−1}] and N ≤ C ᾱ² t² b² d_out² ε^{−2} log(2/δ) (log(2 + m + ᾱtm/ε))^C samples (and, since d_out ≤ C m^{k−1} and b ≤ m, N ≤ C ᾱ² t² m^{2k} ε^{−2} log(2/δ) (log(2 + m + ᾱtm/ε))^C) whose output L̂_{B_in} is always a valid k-local Lindblad generator supported on B_in such that for every L with a geometrically (k, r₀)-local GKSL decomposition of weighted strength at most ᾱ whose coefficient restrictions satisfy Assumption 8.2 with Δ_LR(dist(A, B_in^c), t, A) ≤ ε/3, with probability at least 1 − δ, |Tr[O e^{tL}(ρ₀)] − Tr[O e^{tL̂_{B_in}}(ρ_{0,B_in})]| ≤ ε‖O‖_∞; (ii) (pinned reading of the final sentence) for polynomial volume growth |B_R({x})| ≤ C_vol(1 + R)^D and the finite-range tail (58) with constant C'_k, there is C' (depending on k, q, r₀, C_vol, D, C'_k) such that radii R_in ≥ 0, R_out = R_in + r₀ exist with Δ_LR(dist(A, B_in^c), t, A) ≤ ε/3 and m ≤ C'(1 + ᾱt + log(1/ε))^D.
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: "the protocol" with product-Pauli shots (S3, Assumption 4.4) → existence of a nonadaptive Protocol chosen from the supplied inputs only: N shots with uniformly drawn seeds, each preparing a product Pauli eigenstate, evolving under e^{tL} for one time t and measuring every qubit in a product Pauli basis, outcomes by the Born rule; success probability succProb; reason: the access model of p. 3 and Assumption 4.4; seeds cover the random product-Pauli ensembles; the protocol is fixed before L (S6)
--   - reading: Õ_k(X) sample/time bounds and "polylogarithmically many" times → ≤ C·X·(log(2 + {phi}))^C with one constant C depending only on k, fixed before all other inputs; reason: the paper hides constants depending on k and polylog factors; the polylog argument is the one the proof produces (S4)
--   - reading: log(n/δ) (resp. log(|Ω|/δ), log(1/δ)) → log(2n/δ) (resp. log(2|Ω|/δ), log(2/δ)); reason: at n = 1 and δ → 1 the printed form forces zero samples, which no protocol meets (S5)
--   - reading: time window of the shots not printed in the statement → times in [0, (4ᾱk)^{−1}]; reason: the access model of p. 3 (all experiments use t ∈ [0, (4ᾱk)^{−1}]); the proof runs the derivative routine of Section 4 on the true L, whose strength is ≤ ᾱ
--   - reading: Õ_k hides constants depending on k and the Lieb–Robinson constants, polylog factors → one C depending on k, q, r₀; polylog argument 2 + m + ᾱtm/ε; reason: the union bound over PTM pairs in B_out contributes log m (p. 46: constants "not on n except through m")
--   - generalization: A := supp(O) → any nonempty region A ⊇ supp(O) with |A| ≤ q; reason: the proof uses only that O is supported in A; specializes to A = supp(O)
--   - encoding: L̂_{B_in} supported on B_in evaluated on ρ_{0,B_in} → an n-qubit generator with a local-positive decomposition supported in B_in (acting trivially outside), evaluated on ρ₀; reason: for O supported in A ⊆ B_in the two expectation values coincide
--   - encoding: geometrically (k, r₀)-local GKSL decomposition as in Lemma 8.1; Assumption 8.2 for its coefficient restrictions → GeoLocal μ k r₀ D, alphaD k D ≤ ᾱ, Assump82 μ (genK k D) Δ_LR with distances in [0, ∞] (dist(A, ∅) = ∞); reason: same hypotheses
--   - reading: final sentence: "For polynomial volume growth and exponential Lieb–Robinson tails, m = poly(t, log(1/ε))…" → pinned second conjunct: under |B_R({x})| ≤ C_vol(1+R)^D and the finite-range tail (58), some R_in ≥ 0 has Δ_LR ≤ ε/3 and |B_{R_in+r₀}(A)| ≤ C′(1 + ᾱt + log(1/ε))^D; reason: pinned reading (brief)
--   - encoding: d_out = O_k(m^{k−1}), b ≤ m, second sample bound → conjuncts d_out ≤ C m^{k−1} and N ≤ C ᾱ²t²m^{2k}ε^{−2}log(2/δ)(…)^C; reason: stated consequences
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Theorem 8.3, p. 46

import Mathlib
import Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol
import Definitions.hex_10.hex_4b.Def_RobustLindbladLearn_Geometry

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Theorem 8.3 (Learning local verification parameters), arXiv:2606.23652v2, p. 46. Fix `k ≥ 1`,
`q ≥ 1` and a finite range `r₀ > 0`. There is `C` (depending only on `k, q, r₀`) such that:
(i) for every `n`, metric on `[n]`, observable `O` (Hermitian) supported on a nonempty region `A`
with `|A| ≤ q`, product input `ρ₀ = ⊗_j σ_j`, `t > 0`, `ε, δ ∈ (0, 1)`, supplied `ᾱ > 0` and radii
`R_in ≥ 0`, `R_out ≥ R_in + r₀` (`B_in = B_{R_in}(A)`, `b = |B_in|`, `B_out = B_{R_out}(A)`,
`m = |B_out|`, `d_out` as in (59)), there is a nonadaptive product-Pauli protocol with times in `[0, (4ᾱk)^{−1}]` and
`N ≤ C ᾱ² t² b² d_out² ε^{−2} log(2/δ) (log(2 + m + ᾱtm/ε))^C` samples (and, since `d_out ≤ C m^{k−1}`
and `b ≤ m`, `N ≤ C ᾱ² t² m^{2k} ε^{−2} log(2/δ) (log(2 + m + ᾱtm/ε))^C`) whose output `L̂_{B_in}` is
always a valid `k`-local Lindblad generator supported on `B_in` such that for every `L` with a
geometrically `(k, r₀)`-local GKSL decomposition of weighted strength at most `ᾱ` whose coefficient
restrictions satisfy Assumption 8.2 with `Δ_LR(dist(A, B_in^c), t, A) ≤ ε/3`, with probability at
least `1 − δ`, `|Tr[O e^{tL}(ρ₀)] − Tr[O e^{tL̂_{B_in}}(ρ_{0,B_in})]| ≤ ε‖O‖_∞`;
(ii) (pinned reading of the final sentence) for polynomial volume growth
`|B_R({x})| ≤ C_vol(1 + R)^D` and the finite-range tail (58) with constant `C'_k`, there is `C'`
(depending on `k, q, r₀, C_vol, D, C'_k`) such that radii `R_in ≥ 0`, `R_out = R_in + r₀` exist with
`Δ_LR(dist(A, B_in^c), t, A) ≤ ε/3` and `m ≤ C'(1 + ᾱt + log(1/ε))^D`. -/
theorem theorem_8_3 (k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) (r0 : ℝ) (hr0 : 0 < r0) :
    ∃ C : ℝ, 0 < C ∧
    (∀ (n : ℕ) (μ : SiteMetric n) (A : Finset (Fin n)) (O : MOp n), A.Nonempty → A.card ≤ q →
      O.IsHermitian → SuppOn A O → ∀ σ : Fin n → Op Bool, (∀ j, IsDensity (σ j)) →
      ∀ t ε δ abar Rin Rout : ℝ, 0 < t → 0 < ε → ε < 1 → 0 < δ → δ < 1 → 0 < abar →
      0 ≤ Rin → Rin + r0 ≤ Rout →
      ∃ P : Protocol n (SOp n),
        P.TimesIn (4 * abar * k)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 * t ^ 2 * ((ball μ Rin A).card : ℝ) ^ 2 *
          (dOut μ k r0 (ball μ Rout A) : ℝ) ^ 2 / ε ^ 2 * Real.log (2 / δ) *
          (Real.log (2 + (ball μ Rout A).card + abar * t * (ball μ Rout A).card / ε)) ^ C ∧
        (dOut μ k r0 (ball μ Rout A) : ℝ) ≤ C * ((ball μ Rout A).card : ℝ) ^ (k - 1) ∧
        (P.N : ℝ) ≤ C * abar ^ 2 * t ^ 2 * ((ball μ Rout A).card : ℝ) ^ (2 * k) / ε ^ 2 *
          Real.log (2 / δ) * (Real.log (2 + (ball μ Rout A).card + abar * t * (ball μ Rout A).card / ε)) ^ C ∧
        (∀ ρ, IsValidOn k (ball μ Rin A) (P.output ρ)) ∧
        ∀ D : Decomp n, GeoLocal μ k r0 D → alphaD k D ≤ abar →
          ∀ ΔLR : ENNReal → ℝ → Finset (Fin n) → ℝ, Assump82 μ (genK k D) ΔLR →
          ΔLR (setDist μ A (ball μ Rin A)ᶜ) t A ≤ ε / 3 →
          1 - δ ≤ succProb P (genK k D) (fun Lh =>
            ‖(O * app (evolution (genK k D) t) (tensorQ σ)).trace -
              (O * app (evolution Lh t) (tensorQ σ)).trace‖ ≤ ε * opNorm O)) ∧
    ∀ Cvol Dim Ck' : ℝ, 0 < Cvol → 0 ≤ Dim → 0 < Ck' → ∃ C' : ℝ, 0 < C' ∧
      ∀ (n : ℕ) (μ : SiteMetric n), (∀ (x : Fin n) (R : ℝ), 0 ≤ R →
          ((ball μ R {x}).card : ℝ) ≤ Cvol * (1 + R) ^ Dim) →
        ∀ (A : Finset (Fin n)) (t ε abar : ℝ), A.Nonempty → A.card ≤ q → 0 < t → 0 < ε → ε < 1 →
          0 < abar →
          ∃ Rin : ℝ, 0 ≤ Rin ∧ DeltaFR Ck' abar r0 (setDist μ A (ball μ Rin A)ᶜ) t A ≤ ε / 3 ∧
            ((ball μ (Rin + r0) A).card : ℝ) ≤ C' * (1 + abar * t + Real.log (1 / ε)) ^ Dim := by sorry

end RobustLindbladLearn
