-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval3_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:05:55.911482+00:00
-- url     : https://prove2.me/submissions/9e95219c-038a-44aa-b992-1d71223cc07f

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Theorems.hex_80.hex_61.Thm_FD1D_BellmanCertificate_DPoly_eval_mul
import Theorems.hex_0b.hex_88.Thm_FD1D_BellmanCertificate_eval2_zero
import Theorems.hex_f3.hex_29.Thm_FD1D_BellmanCertificate_eval2_add
import Theorems.hex_83.hex_f8.Thm_FD1D_BellmanCertificate_eval2_mul
attribute [local simp] FD1D.BellmanCertificate.eval2_zero
attribute [local simp] FD1D.BellmanCertificate.eval2_add
attribute [local simp] FD1D.BellmanCertificate.eval2_mul

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution (p q : Poly3) (u v z : ℝ) :
    eval3 (p * q) u v z = eval3 p u v z * eval3 q u v z := by
  apply DPoly.eval_mul
  · exact eval2_zero v z
  · intro a b
    exact eval2_add a b v z
  · intro a b
    exact eval2_mul a b v z
end FD1D.BellmanCertificate
