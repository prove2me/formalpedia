-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.lStar_part1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:36:54.140443+00:00
-- url     : https://prove2.me/submissions/9b640763-b956-4f08-a1dd-821d997f0ed9

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_d8.hex_2a.Thm_Formalism_MainNotions_TwistedPlaces_L_ge_one
import Theorems.hex_d3.hex_2d.Thm_Formalism_MainNotions_TwistedPlaces_lStar_pos
import Theorems.hex_ad.hex_78.Thm_Formalism_MainNotions_TwistedPlaces_lStar_mul_Den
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
theorem _root_.solution : lStar L * ((D.R.n : ℝ) * (D.R.t : ℝ) ^ 2 * ((D.R.N D.R.m : ℝ) + D.R.t) * large₂ L ^ 2) ≤
    D.R.m * L.sc.b := by
  rw [← lStar_mul_Den L]
  apply mul_le_mul_of_nonneg_left _ (lStar_pos L).le
  have hS := L.Sc_pos
  have hLg := L_ge_one L
  have ht : (0 : ℝ) ≤ D.R.t := Nat.cast_nonneg _
  have h0 : 0 ≤ (D.R.k : ℝ) * (D.R.n : ℝ) ^ 2 * (L.Sc + D.R.t + large₂ L) :=
    mul_nonneg (by positivity) (by linarith)
  unfold Den
  linarith
end Formalism.MainNotions.TwistedPlaces
