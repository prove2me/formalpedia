-- Prove2me | solution 1 for FD1D.normalizedResidual_nonnegative
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:32:41.839668+00:00
-- url     : https://prove2.me/submissions/7776011c-92bf-4956-8b68-3b264cd7617f

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Theorems.hex_fa.hex_40.Thm_FD1D_normalizedResidual_mul_denominator
import Theorems.hex_1a.hex_4f.Thm_FD1D_bellmanPolynomial_nonnegative

set_option autoImplicit true
open FD1D
noncomputable section
namespace FD1D
theorem _root_.solution
    {s r v : ℝ}
    (hs : 0 ≤ s) (hrLower : -s < r) (hrUpper : r ≤ 1 / 2)
    (hv : 0 ≤ v) (hvUpper : v ≤ s / 2) :
    0 ≤ normalizedResidual s r v := by
  have hs1 : 0 < s + 1 := by linarith
  have hs2 : 0 < s + 2 := by linarith
  have hM : 0 < s + 2 + 2 * v := by linarith
  have hP :=
    bellmanPolynomial_nonnegative hs hrLower hrUpper hv hvUpper
  rw [← normalizedResidual_mul_denominator hs1.ne' hs2.ne' hM.ne'] at hP
  have hden : 0 < bellmanDenominator s v := by
    unfold bellmanDenominator
    positivity
  exact nonneg_of_mul_nonneg_left hP hden
end FD1D
