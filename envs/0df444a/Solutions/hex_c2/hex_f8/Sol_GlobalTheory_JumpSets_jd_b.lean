-- Prove2me | solution 1 for GlobalTheory.JumpSets.jd_b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:55:50.155814+00:00
-- url     : https://prove2.me/submissions/ac3fe3e1-2517-4080-9554-1f2739bad279

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Definitions.hex_cb.hex_61.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JumpSetDistinctOfRealPlaceFacts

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
theorem _root_.solution (F : JFacts L j ρ) (a : Fin D.R.m) : 0 < (D.hc ρ).b a := by
  have h1 := F.s_gt
  have h2 := F.low_le a
  have h3 := F.Sc_pos
  have h5 : ((sz D j ρ - (D.hc ρ).b a : ℚ) : ℝ) ≤ ((|sz D j ρ - (D.hc ρ).b a| : ℚ) : ℝ) :=
    Rat.cast_le.mpr (le_abs_self _)
  have h6 : ((sz D j ρ - (D.hc ρ).b a : ℚ) : ℝ) = ((sz D j ρ : ℚ) : ℝ) - (((D.hc ρ).b a : ℚ) : ℝ) := by
    push_cast; ring
  have h4 : (0 : ℝ) ≤ D.R.t := by positivity
  have : (0 : ℝ) < (((D.hc ρ).b a : ℚ) : ℝ) := by linarith
  exact_mod_cast this
end GlobalTheory.JumpSets
