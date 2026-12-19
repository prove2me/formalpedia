-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.EvenLat.Cinv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T16:37:07.624158+00:00
-- url     : https://prove2.me/submissions/cc0e62c3-fabc-4e1b-b529-eab654e0bf6c

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_9f.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_ExistsEvenPositiveDefiniteIntMatrixDetSq
import Theorems.hex_fd.hex_61.Thm_GlobalTheory_HilbertThetaSeries_EvenLat_CA
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.EvenLat
namespace GlobalTheory.HilbertThetaSeries.EvenLat
theorem _root_.solution (n : ℕ) : (Cm ℝ n)⁻¹ = ((n : ℝ) + 1)⁻¹ • Am ℝ n := by
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, CA, smul_smul, inv_mul_cancel₀ hn, one_smul]
end GlobalTheory.HilbertThetaSeries.EvenLat
