-- Prove2me | solution 1 for RootFieldNumerics.M5.Maj.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:12:15.720859+00:00
-- url     : https://prove2.me/submissions/13406b24-21d4-4b85-850b-559bc25c6cf4

import Definitions.hex_66.hex_2b.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltCMul
import Definitions.hex_f6.hex_38.Def_Development_WeilBound_CoreStatements_FlagImmersions_RrCoeffSucc
import Theorems.hex_1f.hex_9d.Thm_RootFieldNumerics_M5_Maj_nonneg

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
theorem _root_.solution {f : Polynomial ℝ} {c A c' A' : ℝ} (h : Maj f c A) (hA : 0 ≤ A) (hc : c ≤ c') (hA' : A ≤ A') :
    Maj f c' A' := by
  intro s
  have h0 := h.nonneg
  refine (h s).trans ?_
  have h1 : A ^ s ≤ A' ^ s := pow_le_pow_left₀ hA hA' s
  have h2 : c * A ^ s ≤ c' * A' ^ s := mul_le_mul hc h1 (pow_nonneg hA s) (h0.trans hc)
  exact div_le_div_of_nonneg_right h2 (Nat.cast_nonneg _)
end Maj
end RootFieldNumerics.M5
