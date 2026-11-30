-- Prove2me | solution 1 for Formalism.CL.term_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:40:32.088868+00:00
-- url     : https://prove2.me/submissions/615faebf-476f-4cd1-97b6-f6865e8e948d

import Definitions.hex_04.hex_a8.Def_Formalism_WachModuleLifts_Statement
import Definitions.hex_12.hex_3e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaCLower
import Theorems.hex_21.hex_ce.Thm_Formalism_CL_one_le_p_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.CL
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.CL
theorem _root_.solution (N i k : ℕ) (a b : ℚ_[p]) (ha : ‖a‖ ≤ (p : ℝ) ^ (i / N))
    (hb : ‖b‖ ≤ (p : ℝ) ^ (k / N)) : ‖a * b‖ ≤ (p : ℝ) ^ ((i + k) / N) := by
  rw [norm_mul]
  calc ‖a‖ * ‖b‖ ≤ (p : ℝ) ^ (i / N) * (p : ℝ) ^ (k / N) :=
        mul_le_mul ha hb (norm_nonneg _) (by positivity)
    _ = (p : ℝ) ^ (i / N + k / N) := by rw [pow_add]
    _ ≤ _ := pow_le_pow_right₀ one_le_p_real (Nat.div_add_div_le_add_div)
end Formalism.CL
