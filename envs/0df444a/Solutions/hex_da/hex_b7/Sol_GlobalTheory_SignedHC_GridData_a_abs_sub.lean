-- Prove2me | solution 1 for GlobalTheory.SignedHC.GridData.a_abs_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:43:55.837726+00:00
-- url     : https://prove2.me/submissions/717abd83-ef75-4013-aaa8-07d90554c699

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_9c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParametersSpacingAndGap
import Theorems.hex_8d.hex_c3.Thm_GlobalTheory_SignedHC_GridData_a_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Theta
open GlobalTheory GlobalTheory.SignedHC GlobalTheory.SignedHC.GridData
variable {G : GridData}
namespace GlobalTheory.SignedHC.GridData
theorem _root_.solution {i j : ℕ} (h : i ≠ j) : (G.ga : ℝ) ≤ |((G.a i : ℚ) : ℝ) - ((G.a j : ℚ) : ℝ)| := by
  rw [a_real, a_real]
  have h3 : (0 : ℝ) ≤ G.ga := by positivity
  rcases lt_or_gt_of_ne h with h | h
  · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    exact le_abs.2 (Or.inl (by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ j - i - 1) h3]))
  · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    exact le_abs.2 (Or.inr (by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ i - j - 1) h3]))
end GlobalTheory.SignedHC.GridData
