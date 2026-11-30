-- Prove2me | solution 1 for RootFieldNumerics.M5.rr_coeff_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:35:18.864601+00:00
-- url     : https://prove2.me/submissions/e69a156a-68de-4ead-a5cb-ce9c13995750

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
variable {R : Type} [CommRing R]
namespace RootFieldNumerics.M5
theorem _root_.solution (w : ℕ → R) (m N : ℕ) : (rr w (m + 1) (N + 1)).coeff 0 =
    w N * (rr w m (N + 1)).coeff 0 - w N * (rr w m N).coeff 0 := by
  rw [rr, sub_mul, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul_zero]
  ring
end RootFieldNumerics.M5
