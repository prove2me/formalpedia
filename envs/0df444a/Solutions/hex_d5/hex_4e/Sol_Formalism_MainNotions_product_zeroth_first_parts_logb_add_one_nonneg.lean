-- Prove2me | solution 1 for Formalism.MainNotions.product_zeroth_first_parts.logb_add_one_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:15:15.016151+00:00
-- url     : https://prove2.me/submissions/34fae717-c16b-41b2-aae9-a46375a2c9eb

import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_4c.hex_91.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_LogbAddOneNonneg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_zeroth_first_parts
namespace Formalism.MainNotions.product_zeroth_first_parts
theorem _root_.solution {l : ℕ} (hl : 1 < l) {a : ℝ} (ha : (l : ℝ) ≤ a) : 0 ≤ Real.logb l a + 1 := by
  have h1 : (1 : ℝ) < l := by exact_mod_cast hl
  have h2 := Real.logb_nonneg h1 (le_trans h1.le ha)
  linarith
end Formalism.MainNotions.product_zeroth_first_parts
