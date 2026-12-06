-- Prove2me | Theorems.hex_05.hex_68.Thm_ssc_d1_rational_arithmetic
-- name    : ssc_d1_rational_arithmetic
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:59:45.92126+00:00
-- url     : https://prove2.me/theorems/0568c127-c201-502e-a481-5565bfb1b804
-- title:
--   Exact rational coefficient-list arithmetic for Hermite recovery
-- statement:
--   Finite rational lists implement polynomial addition, subtraction, convolution, powers and the local geometric inverse. Their indexed entries give the coefficients of the corresponding exact polynomials.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, finite Hermite reconstruction. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_f6.hex_e6.Def_SscRationalRecovery

theorem ssc_d1_rational_arithmetic :
    let read := Ssc.D1.RingCode.readPolynomial (id : ℚ → ℚ)
    Ssc.D1.RationalJet.ops.Correct read ∧
    (∀ (E : List ℚ) (n : ℕ), read (Ssc.D1.RationalJet.ops.power [1] E n)=(read E)^n) ∧
    (∀ (E : List ℚ) (n : ℕ), read (Ssc.D1.RationalJet.inverse E n)=Ssc.D1.inverseJet n (read E)) ∧
    ∀ (xs : List ℚ) (j : ℕ), (read xs).coeff j=xs[j]?.getD 0 := by sorry
