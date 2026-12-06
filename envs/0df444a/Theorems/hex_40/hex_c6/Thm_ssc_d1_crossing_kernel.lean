-- Prove2me | Theorems.hex_40.hex_c6.Thm_ssc_d1_crossing_kernel
-- name    : ssc_d1_crossing_kernel
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:29.365097+00:00
-- url     : https://prove2.me/theorems/40c63c1b-84ce-58f1-97de-5532b0838e64
-- title:
--   Crossing expansion of the actual centered Cauchy entry
-- statement:
--   For the lifted grid weights and a crossing tile whose base denominator has valuation v at most i, evaluating the omitted-factor identity gives the finite geometric mode expansion and its per-mode two-adic divisibility.
-- source:
--   OpenAI, The Exponential Time Hypothesis is False (October 25, 2026), Appendix D, crossing Cauchy entries. https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/build/quantitative-contraction.tex

import Definitions.hex_30.hex_2c.Def_SscCrossing

theorem ssc_d1_crossing_kernel {R : Type} [CommRing R] (hom : Ssc.D1.dyadicIntegers →+* R)
    {a : ℕ} (base t r : Ssc.D1.Grid a) (p i v j : ℕ) (va : v ≤ a) (vi : v ≤ i)
    (d : ℤ) (odd : Odd d)
    (offset : (t.val : ℤ)-r.val=2^v*d-2^(i+1)*j)
    (P Q : Polynomial Ssc.D1.dyadicIntegers)
    (numerator : P.map Ssc.D1.dyadicIntegers.subtype=Ssc.D1.shiftedWeight base t r)
    (diagonal : Q.map Ssc.D1.dyadicIntegers.subtype=Ssc.D1.shiftedWeight base t t)
    (z : R) (precision : (2:R)^(p+1)=0) :
    P.eval₂ hom z = (Finset.range p).sum (fun b =>
      Ssc.D1.tileCoefficient a i v d z (Q.eval₂ hom z) b * (j:R)^b) ∧
    ∀ b, (2:R)^(b+1) ∣ Ssc.D1.tileCoefficient a i v d z (Q.eval₂ hom z) b := by sorry
