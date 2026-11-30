-- Prove2me | solution 1 for GlobalTheory.Mem.An.psi_le_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:05:58.281509+00:00
-- url     : https://prove2.me/submissions/380621d8-60f7-42ba-bf6d-7645caabc8c1

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SumVonMangoldtLeTwoMul
import Theorems.hex_d3.hex_99.Thm_GlobalTheory_Mem_An_psi_le_two_mul_small
import Theorems.hex_2e.hex_cf.Thm_GlobalTheory_Mem_An_psi_le_of_le_sqrt
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An
namespace GlobalTheory.Mem.An
theorem _root_.solution {y : ℝ} (h0 : 0 ≤ y) : Chebyshev.psi y ≤ 2 * y := by
  rcases le_total y 100 with h | h
  · exact psi_le_two_mul_small h0 h
  have hs : √y * √y = y := Real.mul_self_sqrt h0
  have h10 : 10 ≤ √y := Real.le_sqrt_of_sq_le (by linarith)
  rcases le_total (√y) 100 with h' | h'
  · have := psi_le_of_le_sqrt (C := 2) (by norm_num) (by linarith : 1 ≤ y)
      (fun z hz hz' => psi_le_two_mul_small hz (hz'.trans h'))
    nlinarith
  · have h4 : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    have := psi_le_of_le_sqrt (C := 6) (by norm_num) (by linarith : 1 ≤ y)
      (fun z hz _ => (Chebyshev.psi_le_const_mul_self hz).trans
        (mul_le_mul_of_nonneg_right (by linarith) hz))
    nlinarith
end GlobalTheory.Mem.An
