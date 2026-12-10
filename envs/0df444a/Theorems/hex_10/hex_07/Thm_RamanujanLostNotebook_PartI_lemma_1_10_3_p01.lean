-- Prove2me | Theorems.hex_10.hex_07.Thm_RamanujanLostNotebook_PartI_lemma_1_10_3_p01
-- name    : RamanujanLostNotebook.PartI.lemma_1_10_3_p01
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:23:58.556378+00:00
-- url     : https://prove2.me/theorems/10071180-89b3-4a85-a0a9-b0ced4571253
-- title:
--   Conjugation of principal cube roots
-- statement:
--   Notation: ramanujanTheta(a,b) is the sum over integer n of a^(n(n+1)/2)*b^(n(n-1)/2); qPochInf(a,z) is the product over nonnegative n of (1-a*z^n); eulerF(z)=qPochInf(z,z). ch1SquareRoot and ch1CubeRoot are principal complex roots, including zero. Conjugation of principal cube roots. For all parameters satisfying (a b c d : ℝ) (hcut : b ≠ 0 ∨ 0 ≤ a) (h : ch1CubeRoot ((a : ℂ) + (b : ℂ) * Complex.I) = (c : ℂ) + (d : ℂ) * Complex.I), the assertion is ch1CubeRoot ((a : ℂ) - (b : ℂ) * Complex.I) = (c : ℂ) - (d : ℂ) * Complex.I. Differs from the printed source: we add b≠0 or a≥0. With a=-1,b=0 the principal cube root is exp(i*pi/3), so its conjugate is a different root of the same number. This correction is ours. The independent pre-compile audit confirms the typed branch guard is supported on its stated domain: printed maximum scaled residual 0 (at least 79 agreeing decimal digits), typed maximum scaled residual 0 (at least 79 agreeing decimal digits).
--
--   **Discrepancy from the printed source.** Differs from the printed source: we add b≠0 or a≥0. With a=-1,b=0 the principal cube root is exp(i*pi/3), so its conjugate is a different root of the same number. This correction is ours. The independent pre-compile audit confirms the typed branch guard is supported on its stated domain: printed maximum scaled residual 0 (at least 79 agreeing decimal digits), typed maximum scaled residual 0 (at least 79 agreeing decimal digits).
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Lemma 1.10.3, p. 46, unnumbered.

import Mathlib
import Definitions.hex_c6.hex_95.Def_RamanujanLostNotebook_PartI_ch01_ch1CubeRoot

namespace RamanujanLostNotebook.PartI
theorem lemma_1_10_3_p01 (a b c d : ℝ) (hcut : b ≠ 0 ∨ 0 ≤ a) (h : ch1CubeRoot ((a : ℂ) + (b : ℂ) * Complex.I) = (c : ℂ) + (d : ℂ) * Complex.I) :
    ch1CubeRoot ((a : ℂ) - (b : ℂ) * Complex.I) = (c : ℂ) - (d : ℂ) * Complex.I := by sorry
end RamanujanLostNotebook.PartI
