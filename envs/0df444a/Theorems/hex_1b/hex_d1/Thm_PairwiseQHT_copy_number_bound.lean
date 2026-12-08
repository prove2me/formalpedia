-- Prove2me | Theorems.hex_1b.hex_d1.Thm_PairwiseQHT_copy_number_bound
-- name    : PairwiseQHT.copy_number_bound
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:25.125551+00:00
-- url     : https://prove2.me/theorems/1bd1169c-4e5b-5166-97d5-89586eaee9db
-- title:
--   Sufficient copy number, Eqs. (25)-(26) — Err^pg_N(n) ≤ 2Σ_{i<j}√(p_ip_j) ε^n ≤ (N − 1)ε^n, and n ≥ ⌈(log(N − 1) − log δ)/log(1/ε)⌉ copies suffice
-- statement:
--   Let $\{p_i,\rho_i\}_{i=1}^N$ be an ensemble of density operators $\rho_i$ (positive, trace class, $\operatorname{Tr}\rho_i=1$) on a complex Hilbert space $H$ of any dimension with priors $p_i\ge0$, $\sum_ip_i=1$, and $\varepsilon=\max_{i<j}\operatorname{Tr}\sqrt{\rho_i}\sqrt{\rho_j}$. For $n\ge1$ let $\mathrm{Err}^{\mathrm{pg}}_N(n)$ be the PGM error of the $n$-copy ensemble $\{p_i\rho_i^{\otimes n}\}$ on $H^{\otimes n}$. Then
--   $$\mathrm{Err}^{\mathrm{pg}}_N(n)\ \le\ 2\sum_{i<j}\sqrt{p_ip_j}\,\varepsilon^n\ \le\ (N-1)\,\varepsilon^n\qquad(25)$$
--   for every $n\ge1$, and therefore, for $\delta\in(0,1)$ (and $0<\varepsilon<1$), every
--   $$n\ \ge\ \Big\lceil\frac{\log(N-1)-\log\delta}{\log(1/\varepsilon)}\Big\rceil\qquad(26)$$
--   gives $\mathrm{Err}^{\mathrm{pg}}_N(n)\le\delta$.
--
--   Differences from the source:
--   - reading: "in finite or infinite dimension" (A_i ≥ 0) → every complex Hilbert space H (no separability assumed), each A_i positive (0 ≤ A_i, Loewner order) and trace class (published IsModulusTraceClass); reason: the traces in Eqs. (2)-(3) need trace class; every trace-class operator has separable support, so allowing non-separable H changes no instance
--   - encoding: Tr of positive-operator products (real numbers) → real part of the basis-sum trace tr = basisOperatorTrace (published module QAlgorithms_Papers_Independent_Next46_P02); reason: the traces are real; same values
--   - encoding: M_i^pg = S^{-1/2} A_i S^{-1/2}, S^{-1/2} the inverse square root on supp S → pgm A i = the bounded self-adjoint operator M vanishing on ker S with S^{1/2} M S^{1/2} = A_i (IsPGMElement); reason: S^{-1/2} is unbounded in infinite dimension while M_i^pg is bounded; the characterization determines exactly the paper's operator (in finite dimension it is the matrix S^{-1/2}A_iS^{-1/2})
--   - encoding: ρ_i^{⊗n} on H^{⊗n} → any Hilbert space K with a multilinear ι : H^n → K satisfying IsHilbertTensorPower ι, and T i with IsTensorPowerOp ι (ρ i) (T i); the bound is stated for every such realization; reason: these properties determine (K, ι) up to a unique unitary and T i uniquely; the PGM error is unitarily invariant; Mathlib has no completed Hilbert tensor product
--   - encoding: ε := max_{i<j} Tr √ρ_i √ρ_j → IsGreatest {Re Tr(√ρ_i √ρ_j) : i < j} ε (so N ≥ 2); reason: the maximum over pairs is undefined for N ≤ 1; the traces are real
--   - encoding: (26) for δ ∈ (0, 1) → additionally 0 < ε < 1 in the threshold clause; reason: at ε = 1 the quotient has log(1/ε) = 0 and at ε = 0 log(1/ε) = +∞, so (26) is undefined there (Lean's x/0 = 0 and log 0 = 0 would give a junk threshold); for ε = 0, (25) already gives error 0
--   - encoding: copy number n in (25) → n ≥ 1; reason: n is a number of copies; in (26) the threshold is ≥ 1 automatically
--   - encoding: log → Real.log (natural logarithm); reason: the quotient in (26) does not depend on the base
-- source:
--   Kuan-Yi Lee, Ludovico Lami, Sharp pairwise reduction for quantum hypothesis testing, arXiv:2609.28440v1, Sufficient copy number, Eqs. (25)-(26), p. 5

import Mathlib
import Definitions.hex_2a.hex_00.Def_QAlgorithms_Papers_Independent_Next46_P02
import Definitions.hex_45.hex_c6.Def_PairwiseQHT_Errors
import Definitions.hex_bd.hex_6f.Def_PairwiseQHT_TensorPower

open QAlgorithms.Papers.Independent.Next46.P02
open scoped ComplexOrder

universe u v

namespace PairwiseQHT

/-- Lee–Lami, arXiv:2609.28440v1, Eqs. (25)-(26), p. 5 (sufficient copy number): for an
ensemble `{p_i, ρ_i}_{i=1}^N` of density operators with priors on a complex Hilbert space of any
dimension and `ε = max_{i<j} Tr √ρ_i √ρ_j`, the PGM error of `{p_i, ρ_i^{⊗n}}` satisfies
`Err^pg_N(n) ≤ 2 Σ_{i<j} √(p_i p_j) ε^n ≤ (N − 1) ε^n` for every `n ≥ 1` (25); and for
`δ ∈ (0, 1)` (and `0 < ε < 1`, where (26) is defined) every
`n ≥ ⌈(log(N − 1) − log δ)/log(1/ε)⌉` gives `Err^pg_N(n) ≤ δ` (26). The tensor power
`H^{⊗n}` and `ρ_i^{⊗n}` are given by their defining properties. -/
theorem copy_number_bound {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {N : ℕ} (p : Fin N → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (ρ : Fin N → H →L[ℂ] H) (hρ : ∀ i, 0 ≤ ρ i) (hρtc : ∀ i, IsModulusTraceClass (ρ i))
    (hρ1 : ∀ i, tr (ρ i) = 1) (ε : ℝ)
    (hε : IsGreatest {r : ℝ | ∃ i j : Fin N, i < j ∧
      r = (tr (CFC.sqrt (ρ i) * CFC.sqrt (ρ j))).re} ε) :
    (∀ n : ℕ, 1 ≤ n →
      ∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (ι : MultilinearMap ℂ (fun _ : Fin n => H) K) (T : Fin N → K →L[ℂ] K),
        IsHilbertTensorPower ι → (∀ i, IsTensorPowerOp ι (ρ i) (T i)) →
        errPGM (fun i => (p i : ℂ) • T i) ≤
          2 * ∑ i, ∑ j ∈ Finset.Ioi i, Real.sqrt (p i * p j) * ε ^ n) ∧
    (∀ n : ℕ, 1 ≤ n →
      2 * ∑ i, ∑ j ∈ Finset.Ioi i, Real.sqrt (p i * p j) * ε ^ n ≤ ((N : ℝ) - 1) * ε ^ n) ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 → 0 < ε → ε < 1 → ∀ n : ℕ,
      ⌈(Real.log ((N : ℝ) - 1) - Real.log δ) / Real.log (1 / ε)⌉ ≤ (n : ℤ) →
      ∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (ι : MultilinearMap ℂ (fun _ : Fin n => H) K) (T : Fin N → K →L[ℂ] K),
        IsHilbertTensorPower ι → (∀ i, IsTensorPowerOp ι (ρ i) (T i)) →
        errPGM (fun i => (p i : ℂ) • T i) ≤ δ) := by sorry
