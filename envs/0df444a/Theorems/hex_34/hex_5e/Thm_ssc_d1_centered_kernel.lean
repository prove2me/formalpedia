-- Prove2me | Theorems.hex_34.hex_5e.Thm_ssc_d1_centered_kernel
-- name    : ssc_d1_centered_kernel
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:24.170259+00:00
-- url     : https://prove2.me/theorems/345e94f3-73ea-5fa0-ae1a-c3ba5ef07d48
-- title:
--   Integrality and degree of each actual centered Cauchy kernel entry
-- statement:
--   Every centered Cauchy polynomial has degree at most 2L-1 and specializes to the identity kernel at zero. After substitution at any actual grid node it has a polynomial lift over the rationals integral at two.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Lemma D.4, centered kernel. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_8b.hex_82.Def_SscGridKernel

theorem ssc_d1_centered_kernel {a : ℕ} (b r t : Ssc.D1.Grid a) :
    (Ssc.D1.centeredGridRep b t : Ssc.D1.Grid a)=t ∧
    (Ssc.D1.kernelPolynomial b r).natDegree ≤ 2*2^a-1 ∧
    (Ssc.D1.kernelPolynomial b r).eval 0 = (if r=b then 1 else 0) ∧
    ∃ P : Polynomial Ssc.D1.dyadicIntegers, P.map Ssc.D1.dyadicIntegers.subtype =
      (Ssc.D1.kernelPolynomial b r).comp (Polynomial.C (Ssc.D1.centeredGridRep b t:ℚ) +
        Polynomial.C ((2:ℚ)^(a+1))*Polynomial.X) := by sorry
