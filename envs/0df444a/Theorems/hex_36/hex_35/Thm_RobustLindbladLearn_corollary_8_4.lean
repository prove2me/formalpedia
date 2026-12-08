-- Prove2me | Theorems.hex_36.hex_35.Thm_RobustLindbladLearn_corollary_8_4
-- name    : RobustLindbladLearn.corollary_8_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:30.188414+00:00
-- url     : https://prove2.me/theorems/36350c4d-0c21-5d68-9ed9-48872fb0ad5d
-- title:
--   Corollary 8.4 — simultaneous local marginals from one data set with Õ_{k,q}(ᾱ²t²b*²d*²ε^{−2}(q log n + log(1/δ))) samples
-- statement:
--   Corollary 8.4 (Simultaneous local marginals), arXiv:2606.23652v2, pp. 47–48. Fix k ≥ 1, q ≥ 1, r₀ > 0. There is C (depending only on k, q, r₀) such that for every n, metric, product state ρ₀ = ⊗_j σ_j, t > 0, ε, δ ∈ (0, 1), supplied ᾱ > 0 and regions A ⊆ B^in_A ⊆ B^out_A with B_{r₀}(B^in_A) ⊆ B^out_A for every A ∈ A_q = {A : 1 ≤ |A| ≤ q} (m* = max |B^out_A|, b* = max |B^in_A|, d* the maximal (59) over the outer regions, ε_loc = 2^{−q} ε), a single nonadaptive product-Pauli protocol (one shared data set) with times in [0, (4ᾱk)^{−1}] and N ≤ C ᾱ² t² b*² d*² ε^{−2} (q log n + log(2/δ)) (log(2 + m*(1 + ᾱt/ε)))^C samples (and, since b* ≤ m* and d* ≤ C m*^{k−1}, N ≤ C ᾱ² t² m*^{2k} ε^{−2} (q log n + log(2/δ)) (log(2 + m*(1 + ᾱt/ε)))^C) outputs valid k-local generators L̂_{B^in_A} supported on B^in_A such that for every L with a geometrically (k, r₀)-local GKSL decomposition of weighted strength at most ᾱ whose coefficient restrictions satisfy Assumption 8.2 with Δ_LR(dist(A, (B^in_A)^c), t, A) ≤ ε_loc/3 for all A ∈ A_q, with probability at least 1 − δ, for every A ∈ A_q and every Hermitian O_A supported on A with ‖O_A‖_∞ ≤ 1, |Tr[(O_A ⊗ I) e^{tL}(ρ₀)] − Tr[(O_A ⊗ I) e^{tL̂_{B^in_A}}(ρ_{0,B^in_A})]| ≤ ε.
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: "the protocol" with product-Pauli shots (S3, Assumption 4.4) → existence of a nonadaptive Protocol chosen from the supplied inputs only: N shots with uniformly drawn seeds, each preparing a product Pauli eigenstate, evolving under e^{tL} for one time t and measuring every qubit in a product Pauli basis, outcomes by the Born rule; success probability succProb; reason: the access model of p. 3 and Assumption 4.4; seeds cover the random product-Pauli ensembles; the protocol is fixed before L (S6)
--   - reading: Õ_k(X) sample/time bounds and "polylogarithmically many" times → ≤ C·X·(log(2 + {phi}))^C with one constant C depending only on k, fixed before all other inputs; reason: the paper hides constants depending on k and polylog factors; the polylog argument is the one the proof produces (S4)
--   - reading: log(n/δ) (resp. log(|Ω|/δ), log(1/δ)) → log(2n/δ) (resp. log(2|Ω|/δ), log(2/δ)); reason: at n = 1 and δ → 1 the printed form forces zero samples, which no protocol meets (S5)
--   - reading: time window of the shots not printed in the statement → times in [0, (4ᾱk)^{−1}]; reason: the access model of p. 3 (all experiments use t ∈ [0, (4ᾱk)^{−1}]); the proof runs the derivative routine of Section 4 on the true L, whose strength is ≤ ᾱ
--   - reading: Õ_{k,q} → one C depending on k, q, r₀; polylog argument 2 + m*(1 + ᾱt/ε); reason: Theorem 8.3's hidden factors depend on n only through m (p. 46), and the union bound over the N_q regions and their PTM pairs (p. 48) contributes only the explicit q log n and log m*
--   - reading: regions B^in_A ⊆ B^out_A chosen for A → hypothesis A ⊆ B^in_A in addition; reason: implicit in the notation O_A ⊗ I_{B^in_A∖A}
--   - encoding: L̂_{B^in_A} on B^in_A evaluated on ρ_{0,B^in_A} → n-qubit generators supported in B^in_A evaluated on ρ₀; reason: same expectation values for O_A supported in A ⊆ B^in_A
--   - encoding: d* = O_k(m*^{k−1}), b* ≤ m*, second bound → conjuncts; reason: stated consequences
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Corollary 8.4, pp. 47–48

import Mathlib
import Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol
import Definitions.hex_10.hex_4b.Def_RobustLindbladLearn_Geometry

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Corollary 8.4 (Simultaneous local marginals), arXiv:2606.23652v2, pp. 47–48. Fix `k ≥ 1`,
`q ≥ 1`, `r₀ > 0`. There is `C` (depending only on `k, q, r₀`) such that for every `n`, metric,
product state `ρ₀ = ⊗_j σ_j`, `t > 0`, `ε, δ ∈ (0, 1)`, supplied `ᾱ > 0` and regions
`A ⊆ B^in_A ⊆ B^out_A` with `B_{r₀}(B^in_A) ⊆ B^out_A` for every `A ∈ A_q = {A : 1 ≤ |A| ≤ q}`
(`m* = max |B^out_A|`, `b* = max |B^in_A|`, `d*` the maximal (59) over the outer regions,
`ε_loc = 2^{−q} ε`), a single nonadaptive product-Pauli protocol (one shared data set) with times in
`[0, (4ᾱk)^{−1}]` and
`N ≤ C ᾱ² t² b*² d*² ε^{−2} (q log n + log(2/δ)) (log(2 + m*(1 + ᾱt/ε)))^C` samples (and, since `b* ≤ m*`
and `d* ≤ C m*^{k−1}`, `N ≤ C ᾱ² t² m*^{2k} ε^{−2} (q log n + log(2/δ)) (log(2 + m*(1 + ᾱt/ε)))^C`) outputs
valid `k`-local generators `L̂_{B^in_A}` supported on `B^in_A` such that for every `L` with a
geometrically `(k, r₀)`-local GKSL decomposition of weighted strength at most `ᾱ` whose coefficient
restrictions satisfy Assumption 8.2 with `Δ_LR(dist(A, (B^in_A)^c), t, A) ≤ ε_loc/3` for all
`A ∈ A_q`, with probability at least `1 − δ`, for every `A ∈ A_q` and every Hermitian `O_A`
supported on `A` with `‖O_A‖_∞ ≤ 1`,
`|Tr[(O_A ⊗ I) e^{tL}(ρ₀)] − Tr[(O_A ⊗ I) e^{tL̂_{B^in_A}}(ρ_{0,B^in_A})]| ≤ ε`. -/
theorem corollary_8_4 (k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) (r0 : ℝ) (hr0 : 0 < r0) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ (μ : SiteMetric n) (σ : Fin n → Op Bool), (∀ j, IsDensity (σ j)) →
      ∀ t ε δ abar : ℝ, 0 < t → 0 < ε → ε < 1 → 0 < δ → δ < 1 → 0 < abar →
      ∀ Bin Bout : Finset (Fin n) → Finset (Fin n),
        (∀ A : Finset (Fin n), 1 ≤ A.card → A.card ≤ q →
          A ⊆ Bin A ∧ Bin A ⊆ Bout A ∧ ball μ r0 (Bin A) ⊆ Bout A) →
      ∃ P : Protocol n (Finset (Fin n) → SOp n),
        P.TimesIn (4 * abar * k)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 * t ^ 2 *
          (((Finset.univ.filter (fun A : Finset (Fin n) => 1 ≤ A.card ∧ A.card ≤ q)).sup
            (fun A => (Bin A).card) : ℕ) : ℝ) ^ 2 *
          (((Finset.univ.filter (fun A : Finset (Fin n) => 1 ≤ A.card ∧ A.card ≤ q)).sup
            (fun A => dOut μ k r0 (Bout A)) : ℕ) : ℝ) ^ 2 / ε ^ 2 *
          (q * Real.log n + Real.log (2 / δ)) *
          (Real.log (2 + (((Finset.univ.filter (fun A : Finset (Fin n) =>
            1 ≤ A.card ∧ A.card ≤ q)).sup (fun A => (Bout A).card) : ℕ) : ℝ) * (1 + abar * t / ε))) ^ C ∧
        ((((Finset.univ.filter (fun A : Finset (Fin n) => 1 ≤ A.card ∧ A.card ≤ q)).sup
            (fun A => dOut μ k r0 (Bout A)) : ℕ) : ℝ) ≤
          C * (((Finset.univ.filter (fun A : Finset (Fin n) => 1 ≤ A.card ∧ A.card ≤ q)).sup
            (fun A => (Bout A).card) : ℕ) : ℝ) ^ (k - 1)) ∧
        (P.N : ℝ) ≤ C * abar ^ 2 * t ^ 2 *
          (((Finset.univ.filter (fun A : Finset (Fin n) => 1 ≤ A.card ∧ A.card ≤ q)).sup
            (fun A => (Bout A).card) : ℕ) : ℝ) ^ (2 * k) / ε ^ 2 *
          (q * Real.log n + Real.log (2 / δ)) *
          (Real.log (2 + (((Finset.univ.filter (fun A : Finset (Fin n) =>
            1 ≤ A.card ∧ A.card ≤ q)).sup (fun A => (Bout A).card) : ℕ) : ℝ) * (1 + abar * t / ε))) ^ C ∧
        (∀ ρ, ∀ A : Finset (Fin n), 1 ≤ A.card → A.card ≤ q → IsValidOn k (Bin A) (P.output ρ A)) ∧
        ∀ D : Decomp n, GeoLocal μ k r0 D → alphaD k D ≤ abar →
          ∀ ΔLR : ENNReal → ℝ → Finset (Fin n) → ℝ, Assump82 μ (genK k D) ΔLR →
          (∀ A : Finset (Fin n), 1 ≤ A.card → A.card ≤ q →
            ΔLR (setDist μ A (Bin A)ᶜ) t A ≤ (2 : ℝ) ^ (-(q : ℝ)) * ε / 3) →
          1 - δ ≤ succProb P (genK k D) (fun Lhs =>
            ∀ A : Finset (Fin n), 1 ≤ A.card → A.card ≤ q → ∀ O : MOp n, O.IsHermitian →
              SuppOn A O → opNorm O ≤ 1 →
              ‖(O * app (evolution (genK k D) t) (tensorQ σ)).trace -
                (O * app (evolution (Lhs A) t) (tensorQ σ)).trace‖ ≤ ε) := by sorry

end RobustLindbladLearn
