-- Prove2me | Theorems.hex_0d.hex_ef.Thm_FourDimCert_sign_root_xL_yR_zL
-- name    : FourDimCert.sign_root_xL_yR_zL
-- status  : Proved
-- author  : @studer
-- created : 2026-12-11T20:49:48.370099+00:00
-- url     : https://prove2.me/theorems/0defa6cd-90b9-5e53-908b-df72135e0084
-- title:
--   Dimension-four kissing bound: Bernstein certificate on $[-1,\frac{-1}{4}]\times[\frac{-1}{4},\frac{1}{2}]\times[-1,\frac{-1}{4}]$
-- statement:
--   The terminal boxes of the exact Bernstein subdivision of $[-1,\frac{-1}{4}]\times[\frac{-1}{4},\frac{1}{2}]\times[-1,\frac{-1}{4}]$ pass their recorded tests. Each box has a nonpositive bound for the reduced three-point polynomial or is excluded by the Gram determinant or by the prescribed order of the three pairwise inner products. The coefficients on this box are determined by exact bisection of the original rational certificate.
-- source:
--   Alejandro Zarco, The kissing number in dimension 4 is 24, degree-14 rational certificate. https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json

import Definitions.hex_b9.hex_27.Def_KissingNumberFourCertificate

theorem FourDimCert.sign_root_xL_yR_zL :
  Bernstein.checkTree FourDimCert.rootPolyDegree FourDimCert.rootGramDegree
    (Bernstein.Box.half (Bernstein.Box.half (Bernstein.Box.half FourDimCert.rootBox .x false) .y true) .z false)
    (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree (Bernstein.bisectCoefficients FourDimCert.rootPolyDegree FourDimCert.rootPoly .x false) .y true) .z false)
    (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree (Bernstein.bisectCoefficients FourDimCert.rootGramDegree FourDimCert.rootGram .x false) .y true) .z false)
    (.split .z
      (.outsideOrder)
      (.split .y
        (.split .z
          (.outsideOrder)
          (.split .x
            (.polynomial)
            (.polynomial)))
        (.outsideOrder))) = true := by sorry
