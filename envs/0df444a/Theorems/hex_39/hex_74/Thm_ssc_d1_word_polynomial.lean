-- Prove2me | Theorems.hex_39.hex_74.Thm_ssc_d1_word_polynomial
-- name    : ssc_d1_word_polynomial
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:31.73871+00:00
-- url     : https://prove2.me/theorems/3974859f-1258-5ab2-9b16-f6f7f9f6b79e
-- title:
--   Coefficients of the binary monic search words
-- statement:
--   The implicit-leading-one representation specifies exactly the indicated power-basis coefficients, a monic polynomial and the word's exact degree.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Theorem D.1, construction of the extension polynomial. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_eb.hex_52.Def_SscModulusSearch

theorem ssc_d1_word_polynomial {R : Type} [CommRing R] [Nontrivial R] {n : ℕ} (w : Fin n → Bool) :
    let f := Ssc.D1.wordPolynomial (R:=R) w
    f.Monic ∧ f.natDegree=n ∧ ∀ j : ℕ, f.coeff j=Ssc.D1.monicDigit w j := by sorry
