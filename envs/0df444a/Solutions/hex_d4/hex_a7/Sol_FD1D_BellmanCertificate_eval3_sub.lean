-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval3_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:06:13.024037+00:00
-- url     : https://prove2.me/submissions/69e9adfb-18d4-47ba-9ee2-cda3830b4e7e

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Theorems.hex_86.hex_55.Thm_FD1D_BellmanCertificate_eval3_add
import Theorems.hex_2e.hex_01.Thm_FD1D_BellmanCertificate_eval3_neg
attribute [local simp] FD1D.BellmanCertificate.eval3_add
attribute [local simp] FD1D.BellmanCertificate.eval3_neg

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution (p q : Poly3) (u v z : ℝ) :
    eval3 (p - q) u v z = eval3 p u v z - eval3 q u v z := by
  change eval3 (p + -q) u v z = _
  rw [eval3_add, eval3_neg]
  rfl
end FD1D.BellmanCertificate
