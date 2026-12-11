-- Prove2me | Theorems.hex_2f.hex_cf.Thm_AHU_FFT_lemma_7_1
-- name    : AHU.FFT.lemma_7_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:39.906463+00:00
-- url     : https://prove2.me/theorems/2fcfe6a7-d2d0-586c-bc0a-91563636b02c
-- title:
--   Lemma 7.1: the DFT matrix (ω^{ij}) is invertible with inverse ((1/n) ω^{−ij})
-- statement:
--   Let $R$ be a commutative ring having a principal $n$th root of unity $\omega$, where $n$ has a multiplicative inverse in $R$. Let $A$ be the $n\times n$ matrix whose $ij$th element is $\omega^{ij}$ for $0\le i,j<n$. Then $A^{-1}$ exists ($A$ is a unit of the matrix ring) and the $ij$th element of $A^{-1}$ is $(1/n)\omega^{-ij}$.
--
--   Differences from the source:
--   - encoding: 'A^{−1} exists and its ijth element is (1/n)ω^{−ij}' → IsUnit (dftMatrix ω n) ∧ (dftMatrix ω n)⁻¹ = invDftMatrix ω n (Mathlib's matrix inverse); reason: Mathlib's ⁻¹ on matrices is the two-sided inverse whenever the matrix is a unit; both clauses of the book's conclusion are stated
--   - encoding: 1/n and ω^{−ik} in F^{−1} (pp. 253–254) → Ring.inverse (n : R) and (Ring.inverse ω)^{ik}; reason: under the hypotheses n is a unit and ω is a unit (ω·ω^{n−1} = 1, footnote p. 253), so Ring.inverse is the genuine inverse; no instance changes
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 7.1, p. 253

import Mathlib
import Definitions.hex_17.hex_bd.Def_AHU_FFT_PrincipalRoot
import Definitions.hex_b6.hex_4d.Def_AHU_FFT_DFT

namespace AHU.FFT

/-- **Lemma 7.1** (Aho–Hopcroft–Ullman 1974, p. 253). Let `R` be a commutative ring having a
principal `n`th root of unity `ω`, where `n` has a multiplicative inverse in `R`. Let `A` be the
`n × n` matrix whose `ij`th element is `ω^{ij}` for `0 ≤ i, j < n`. Then `A⁻¹` exists and the
`ij`th element of `A⁻¹` is `(1/n) ω^{-ij}`. -/
theorem lemma_7_1 {R : Type*} [CommRing R] (n : ℕ) (ω : R) (hω : IsPrincipalRoot ω n)
    (hn : IsUnit (n : R)) :
    IsUnit (dftMatrix ω n) ∧ (dftMatrix ω n)⁻¹ = invDftMatrix ω n := by sorry

end AHU.FFT
