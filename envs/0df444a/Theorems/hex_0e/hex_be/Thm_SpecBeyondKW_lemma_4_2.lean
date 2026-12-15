-- Prove2me | Theorems.hex_0e.hex_be.Thm_SpecBeyondKW_lemma_4_2
-- name    : SpecBeyondKW.lemma_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:26:48.35527+00:00
-- url     : https://prove2.me/theorems/0ebe6abb-562f-5340-8500-c8adfb120dc9
-- title:
--   Lemma 4.2 — a Gamma-scaled Z with inflated moments dominating Y’s symmetrized moments
-- statement:
--   Let $n,D$ be positive integers and $Y$ any real random variable ($Y'$ an independent copy). There is a real random variable $Z$ ($Z'$ an independent copy) such that, for every integer $k\ge0$ for which $\mathbb E[Y^k]$ exists, $\mathbb E[Z^k]=\frac{(n+D)^{\uparrow k}}{(n+D)^k}\mathbb E[Y^k]$, and, for every integer $k\ge0$ for which $\mathbb E[(Y-Y')^k]$ exists, $\mathbb E[(Y-Y')^k]\le\mathbb E[(Z-Z')^k]$.
--
--   Differences from the source:
--   - encoding: random variables Y, Z and independent copies → their laws μ, ν on ℝ; the pairs (Y,Y′), (Z,Z′) have laws μ⊗μ, ν⊗ν; reason: every statement concerns only these laws
--   - encoding: "for which E[Yᵏ] exists"; the identity and inequality for Z → Integrable hypothesis; the conclusions include integrability of Zᵏ and (Z − Z′)ᵏ; reason: a Bochner integral of a non-integrable function is 0 in Lean
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Lemma 4.2, p. 24 (PDF 24)

import Mathlib

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

/-- **Lemma 4.2** (`Z` exists, and its symmetric moments dominate `Y`'s), arXiv:2607.27117v1, p. 24. Let `n, D` be
positive integers and `Y` any real random variable, given by its law `μ`; `Y′` is an independent
copy (law `μ ⊗ μ` of `(Y, Y′)`). There is a real random variable `Z` (law `ν`; `Z′` an independent
copy) such that (1) for every `k ≥ 0` for which `E[Yᵏ]` exists,
`E[Zᵏ] = ((n + D)^{↑k} / (n + D)ᵏ) · E[Yᵏ]`, and (2) for every `k ≥ 0` for which
`E[(Y − Y′)ᵏ]` exists, `E[(Y − Y′)ᵏ] ≤ E[(Z − Z′)ᵏ]`. "Exists" is integrability, and both
conclusions include the integrability of the `Z`-side moment. `(n + D)^{↑k}` is
`Nat.ascFactorial (n + D) k = (n + D)(n + D + 1)⋯(n + D + k − 1)`. -/
theorem lemma_4_2 (n D : ℕ) (hn : 0 < n) (hD : 0 < D) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      (∀ k : ℕ, Integrable (fun y : ℝ => y ^ k) μ →
        Integrable (fun z : ℝ => z ^ k) ν ∧
          ∫ z, z ^ k ∂ν = ((n + D).ascFactorial k : ℝ) / ((n + D : ℝ) ^ k) * ∫ y, y ^ k ∂μ) ∧
      (∀ k : ℕ, Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ k) (μ.prod μ) →
        Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ k) (ν.prod ν) ∧
          ∫ p, (p.1 - p.2) ^ k ∂(μ.prod μ) ≤ ∫ p, (p.1 - p.2) ^ k ∂(ν.prod ν)) := by sorry

end SpecBeyondKW
