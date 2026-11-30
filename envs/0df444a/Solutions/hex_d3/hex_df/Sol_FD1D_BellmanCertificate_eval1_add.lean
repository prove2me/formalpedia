-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval1_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:58:28.442147+00:00
-- url     : https://prove2.me/submissions/4e1307a8-4dfe-4a92-823e-5841573cb4ee

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Theorems.hex_57.hex_82.Thm_FD1D_BellmanCertificate_DPoly_coeffs_zero
import Theorems.hex_90.hex_ce.Thm_FD1D_BellmanCertificate_DPoly_coeffs_one
import Theorems.hex_fd.hex_30.Thm_FD1D_BellmanCertificate_DPoly_coeffs_ofNat
import Theorems.hex_85.hex_dd.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_nil
import Theorems.hex_cd.hex_d6.Thm_FD1D_BellmanCertificate_DPoly_evalCoeffs_cons
import Theorems.hex_db.hex_57.Thm_FD1D_BellmanCertificate_DPoly_eval_zero
import Theorems.hex_72.hex_38.Thm_FD1D_BellmanCertificate_DPoly_eval_const
import Theorems.hex_06.hex_05.Thm_FD1D_BellmanCertificate_DPoly_eval_add
import Theorems.hex_3c.hex_1d.Thm_FD1D_BellmanCertificate_eval1_zero
import Theorems.hex_ae.hex_e1.Thm_FD1D_BellmanCertificate_eval1_one
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_zero
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_one
attribute [local simp] FD1D.BellmanCertificate.DPoly.coeffs_ofNat
attribute [local simp] FD1D.BellmanCertificate.DPoly.evalCoeffs_nil
attribute [local simp] FD1D.BellmanCertificate.DPoly.evalCoeffs_cons
attribute [local simp] FD1D.BellmanCertificate.DPoly.eval_zero
attribute [local simp] FD1D.BellmanCertificate.DPoly.eval_const
attribute [local simp] FD1D.BellmanCertificate.eval1_zero
attribute [local simp] FD1D.BellmanCertificate.eval1_one

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution (p q : DPoly ℤ) (z : ℝ) :
    eval1 (p + q) z = eval1 p z + eval1 q z := by
  apply DPoly.eval_add
  · simp
  · simp
end FD1D.BellmanCertificate
