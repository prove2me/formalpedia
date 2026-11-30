-- Prove2me | solution 1 for GlobalTheory.JumpSets.jb_notin_cl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:53:55.384054+00:00
-- url     : https://prove2.me/submissions/5d23bc7b-fc16-4ebf-8ab7-3350cc5229bb

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts
import Theorems.hex_44.hex_4d.Thm_GlobalTheory_JumpSets_realPlace_t_add_one_lt_size
import Theorems.hex_5b.hex_c6.Thm_GlobalTheory_JumpSets_jb_cloud
import Theorems.hex_49.hex_22.Thm_GlobalTheory_JumpSets_jb_low

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JumpSets
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.AdmissibleParameterJ
variable {D : D7}
variable {L : SizeData₂ D} {j : ℕ} {ρ : D.what₂.Tau}
namespace GlobalTheory.JumpSets
theorem _root_.solution (F : JFacts L j ρ) {x : ℚ} (hx : |x - c0 D| ≤ ((D.R.t : ℚ) + 1) / 2) :
    x ∉ cloudJ D j ρ ∪ lowJ D j ρ := by
  rintro (h | h)
  · have h1 := (jb_cloud F h).1
    have h2 := realPlace_t_add_one_lt_size F
    have h3 := le_abs_self (x - c0 D)
    have h4 : (0:ℚ) ≤ D.R.t := Nat.cast_nonneg _
    linarith
  · have h1 := (jb_low F h).1
    linarith
end GlobalTheory.JumpSets
