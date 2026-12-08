-- Prove2me | Theorems.hex_42.hex_c0.Thm_FaginSpectra_section_6_fermat
-- name    : FaginSpectra.section_6_fermat
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:35.734225+00:00
-- url     : https://prove2.me/theorems/42c073c4-bff8-572f-85e3-9699c34ce408
-- title:
--   Unnumbered result, Section 6: $\{n:2^n+1\text{ composite}\}$ and $\{n:2^n+1\text{ prime}\}$ are spectra
-- statement:
--   The set of positive integers $n$ with $2^n+1$ composite ($2^n+1=ab$ with $a,b>1$) is a spectrum, and the set of positive integers $n$ with $2^n+1$ prime is a spectrum.
--
--   Differences from the source:
--   - encoding: finite structures with a nonempty finite universe; spectrum {n : ⟨n⟩ ⊨ ∃Tσ} (pp. 47-49) → finite structures carried by types in Type (FinStr); S ∪ T for disjoint S, T is Mathlib's sum language; spectrumOf T σ evaluated on the universe Fin n; reason: satisfaction is invariant under isomorphism, so the classes are the same
-- source:
--   Fagin 1974, SIAM-AMS Proc. 7, Unnumbered result, Section 6 (PDF 20): 2^n + 1 composite and prime, p. 61 (PDF 20)

import Definitions.hex_85.hex_88.Def_FaginSpectra_Logic

set_option autoImplicit false

namespace FaginSpectra

/-- Unnumbered result, Section 6 (p. 61, PDF 20). `{n : 2ⁿ + 1 is composite}` is a spectrum, and
`{n : 2ⁿ + 1 is prime}` is a spectrum. -/
theorem section_6_fermat :
    IsSpectrum {n : ℕ+ | ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ a * b = 2 ^ (n : ℕ) + 1} ∧
    IsSpectrum {n : ℕ+ | Nat.Prime (2 ^ (n : ℕ) + 1)} := by sorry

end FaginSpectra
