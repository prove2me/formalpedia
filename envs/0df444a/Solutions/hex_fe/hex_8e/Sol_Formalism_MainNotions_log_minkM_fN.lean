-- Prove2me | solution 1 for Formalism.MainNotions.log_minkM_fN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:25:37.104675+00:00
-- url     : https://prove2.me/submissions/1e391f39-337b-4fda-a98c-f08ccc3ae58a

import Definitions.hex_4e.hex_4a.Def_Formalism_SharpRestriction_MuTuOfTuSize
import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_e0.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_AlignN
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_8d.hex_44.Def_Formalism_SharpRestriction_DesignExistsOfChoices
import Theorems.hex_4d.hex_e8.Thm_Formalism_BasicNotions_Ranks_two_le_fN
import Theorems.hex_09.hex_f2.Thm_Formalism_BasicNotions_log_minkM_le_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions
namespace Formalism.MainNotions
theorem _root_.solution (R : Ranks) :
    Real.log (minkM (2 * R.f * R.N R.m) : ℝ) ≤ 12 * R.f * R.N R.m * Real.log ((R.f : ℝ) * R.N R.m) := by
  have hy : (2 : ℝ) ≤ (R.f : ℝ) * R.N R.m := by exact_mod_cast R.two_le_fN
  have h1 := log_minkM_le_two (2 * R.f * R.N R.m)
  have e : ((2 * R.f * R.N R.m : ℕ) : ℝ) = 2 * ((R.f : ℝ) * R.N R.m) := by push_cast; ring
  rw [e] at h1
  have e2 : (2 : ℝ) * (2 * ((R.f : ℝ) * R.N R.m)) = 2 * 2 * ((R.f : ℝ) * R.N R.m) := by ring
  have h2 : Real.log (2 * (2 * ((R.f : ℝ) * R.N R.m))) =
      Real.log 2 + Real.log 2 + Real.log ((R.f : ℝ) * R.N R.m) := by
    rw [e2, Real.log_mul (by norm_num) (by linarith), Real.log_mul (by norm_num) (by norm_num)]
  have h3 : Real.log 2 ≤ Real.log ((R.f : ℝ) * R.N R.m) := Real.log_le_log (by norm_num) hy
  rw [h2] at h1
  have h4 : 2 * (2 * ((R.f : ℝ) * R.N R.m)) * (Real.log 2 + Real.log 2 + Real.log ((R.f : ℝ) * R.N R.m)) ≤
      2 * (2 * ((R.f : ℝ) * R.N R.m)) * (3 * Real.log ((R.f : ℝ) * R.N R.m)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  calc _ ≤ 2 * (2 * ((R.f : ℝ) * R.N R.m)) * (3 * Real.log ((R.f : ℝ) * R.N R.m)) := h1.trans h4
    _ = _ := by ring
end Formalism.MainNotions
