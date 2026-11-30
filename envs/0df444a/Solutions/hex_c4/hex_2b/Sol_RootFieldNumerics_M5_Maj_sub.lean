-- Prove2me | solution 1 for RootFieldNumerics.M5.Maj.sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:26:55.013262+00:00
-- url     : https://prove2.me/submissions/e1e6f4c1-14e8-487b-83c8-8110b8effd2d

import Definitions.hex_66.hex_2b.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltCMul
import Definitions.hex_f6.hex_38.Def_Development_WeilBound_CoreStatements_FlagImmersions_RrCoeffSucc
import Theorems.hex_92.hex_f7.Thm_RootFieldNumerics_M5_Maj_add
import Theorems.hex_ed.hex_23.Thm_RootFieldNumerics_M5_Maj_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open RootFieldNumerics RootFieldNumerics.M5
namespace RootFieldNumerics.M5
namespace Maj
theorem _root_.solution {f g : Polynomial ℝ} {c d A : ℝ} (hf : Maj f c A) (hg : Maj g d A) : Maj (f - g) (c + d) A := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg
end Maj
end RootFieldNumerics.M5
