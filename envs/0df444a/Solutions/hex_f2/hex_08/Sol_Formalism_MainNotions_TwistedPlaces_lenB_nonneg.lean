-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.lenB_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:51:29.950649+00:00
-- url     : https://prove2.me/submissions/481a1d38-8a22-45b4-8b18-1d5fb4c2a793

import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_c0.hex_d0.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallSum
import Definitions.hex_37.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExportBoundOfAdmissible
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution {C : ℝ} (hC : 0 < C) {l : ℕ} (hl : 2 ≤ l) : 0 ≤ lenB L C l := by
  have hf0 : (0 : ℝ) ≤ D.R.f := by positivity
  have hm0 : (0 : ℝ) ≤ D.R.m := by positivity
  have hr0 : (0 : ℝ) ≤ D.R.r := by positivity
  have he := eP_nonneg L hC.le l
  have := rowBr_nonneg L hl
  have := flatB_nonneg L C l
  have hh : 0 ≤ hB L / (l : ℝ) ^ 2 := div_nonneg (by linarith [one_le_hB L]) (by positivity)
  unfold lenB
  split_ifs <;> positivity
end Formalism.MainNotions.TwistedPlaces
