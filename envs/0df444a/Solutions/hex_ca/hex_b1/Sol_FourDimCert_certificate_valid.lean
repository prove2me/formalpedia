-- Prove2me | solution 1 for FourDimCert.certificate_valid
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-11T21:46:22.737518+00:00
-- url     : https://prove2.me/submissions/0f82bae9-c049-4eaf-baf5-d5a2b20524d0

import Definitions.hex_b9.hex_27.Def_KissingNumberFourCertificate
import Theorems.hex_3c.hex_2a.Thm_FourDimCert_sign_root_xL_yL_zL
import Theorems.hex_d1.hex_c2.Thm_FourDimCert_sign_root_xL_yL_zR
import Theorems.hex_0d.hex_ef.Thm_FourDimCert_sign_root_xL_yR_zL
import Theorems.hex_3a.hex_9e.Thm_FourDimCert_sign_root_xL_yR_zR
import Theorems.hex_b8.hex_14.Thm_FourDimCert_sign_root_xR_yL_zL
import Theorems.hex_b7.hex_a0.Thm_FourDimCert_sign_root_xR_yL_zR
import Theorems.hex_f1.hex_28.Thm_FourDimCert_sign_root_xR_yR_zL
import Theorems.hex_a9.hex_6a.Thm_FourDimCert_sign_root_xR_yR_zR

set_option autoImplicit false
set_option maxRecDepth 8192

open Bernstein FourDimCert

private theorem check_split (d g : Degrees) (b : Box) (poly gram : IntTensor)
    (axis : Axis) (left right : SignTree)
    (hl : checkTree d g (b.half axis false) (bisectCoefficients d poly axis false)
      (bisectCoefficients g gram axis false) left = true)
    (hr : checkTree d g (b.half axis true) (bisectCoefficients d poly axis true)
      (bisectCoefficients g gram axis true) right = true) :
    checkTree d g b poly gram (.split axis left right) = true := by
  simp [checkTree, hl, hr]

theorem solution : Bernstein.checkTree FourDimCert.rootPolyDegree FourDimCert.rootGramDegree
    FourDimCert.rootBox FourDimCert.rootPoly FourDimCert.rootGram FourDimCert.certTree = true := by
  apply check_split
  · apply check_split
    · apply check_split
      · exact FourDimCert.sign_root_xL_yL_zL
      · exact FourDimCert.sign_root_xL_yL_zR
    · apply check_split
      · exact FourDimCert.sign_root_xL_yR_zL
      · exact FourDimCert.sign_root_xL_yR_zR
  · apply check_split
    · apply check_split
      · exact FourDimCert.sign_root_xR_yL_zL
      · exact FourDimCert.sign_root_xR_yL_zR
    · apply check_split
      · exact FourDimCert.sign_root_xR_yR_zL
      · exact FourDimCert.sign_root_xR_yR_zR

#print axioms solution
