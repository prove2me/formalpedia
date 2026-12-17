-- Prove2me | solution 1 for GlobalTheory.T.alternating_binomial_sum_eq_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:15.1665+00:00
-- url     : https://prove2.me/submissions/33fa001d-5cba-4304-b47f-3d2e92ac8867

import Mathlib
import Definitions.hex_8c.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingBinomialSumEqPolynomial
import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_fe.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingBinomialSumEqPolynomialStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_6f.hex_6b.Thm_GlobalTheory_LineForm_sum_choose_hs_eq_pm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.LineForm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), C ((-1) ^ j * (m.choose j : ℝ) / (m + j + 1 : ℝ)) * X 0 ^ (m - j) * hs (m + j) = pm m := by
  first | exact @GlobalTheory.LineForm.sum_choose_hs_eq_pm | exact GlobalTheory.LineForm.sum_choose_hs_eq_pm | (intros; apply GlobalTheory.LineForm.sum_choose_hs_eq_pm <;> assumption)
end _root_.GlobalTheory.T
