-- Prove2me | solution 1 for RootFieldNumerics.M5.Maj.neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:28:18.369484+00:00
-- url     : https://prove2.me/submissions/f4479d7a-ea8d-4a23-8c0b-ac777b32116c

import Definitions.hex_66.hex_2b.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltCMul
import Definitions.hex_f6.hex_38.Def_Development_WeilBound_CoreStatements_FlagImmersions_RrCoeffSucc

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
theorem _root_.solution {f : Polynomial ℝ} {c A : ℝ} (hf : Maj f c A) : Maj (-f) c A := by
  intro s
  rw [coeff_neg, abs_neg]
  exact hf s
end Maj
end RootFieldNumerics.M5
