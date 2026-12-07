-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSEuler.summable_cst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:16.354346+00:00
-- url     : https://prove2.me/submissions/e87dc115-ebfb-4b16-96cf-351302fc1325

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_95.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinBasicFirst
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSEuler
open Nat Finset
namespace GlobalTheory.CompanionTheory.RSEuler
theorem _root_.solution : Summable fun n : ℕ => ((n : ℝ) + 2) ^ 2 * (1 / 2 : ℝ) ^ n := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2 (r := 1 / 2) (by norm_num)
  have h2 := ((summable_nat_add_iff 2).2 h).mul_left 4
  refine h2.congr fun n => ?_
  push_cast
  rw [pow_add]
  ring
end GlobalTheory.CompanionTheory.RSEuler
