-- Prove2me | Theorems.hex_17.hex_85.Thm_ssc_d1_linear_substitution
-- name    : ssc_d1_linear_substitution
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:16.813344+00:00
-- url     : https://prove2.me/theorems/17851f13-6b2f-5c66-a97f-651eb78e8520
-- title:
--   Power-basis projection commutes with scalar parameter substitution
-- statement:
--   Applying a rational linear projection to the coefficients commutes with substitution of any rational parameter polynomial, including shifts used for local interpolation.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.5, scalar coordinates. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_20.hex_49.Def_SscTowerJets

theorem ssc_d1_linear_substitution {A : Type} [CommRing A] [Algebra ℚ A] (φ : A →ₗ[ℚ] ℚ)
    (F : Polynomial A) (T : Polynomial ℚ) :
    Ssc.D1.projectPolynomial φ (F.comp (T.map (algebraMap ℚ A)))=(Ssc.D1.projectPolynomial φ F).comp T := by sorry
