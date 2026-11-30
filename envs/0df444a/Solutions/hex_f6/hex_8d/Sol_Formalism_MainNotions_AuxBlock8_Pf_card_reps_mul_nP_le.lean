-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.card_reps_mul_nP_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:51:10.806794+00:00
-- url     : https://prove2.me/submissions/f2793398-25e1-4a11-9277-7900de175c68

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_04.hex_96.Thm_Formalism_MainNotions_AuxBlock8_Pf_card_reps_mul_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (X : Inst D L) (p : ℕ) : ((reps X p).card : ℝ) * (nP D p : ℝ) ≤ (D.R.f : ℝ) := by
  have h := card_reps_mul_le X p
  have hf : D.R.f = 2 * D.R.n := rfl
  by_cases hs : IsSg D p
  · have h1 : stepP D p = 2 • hP D p := by unfold stepP; rw [if_pos hs]
    have h2 : nP D p = 2 * addOrderOf (2 • hP D p) := by unfold nP; rw [if_pos hs]
    rw [h1] at h
    rw [h2, hf]
    have : (reps X p).card * (2 * addOrderOf (2 • hP D p)) ≤ 2 * D.R.n := by nlinarith
    exact_mod_cast this
  · have h1 : stepP D p = hP D p := by unfold stepP; rw [if_neg hs]
    have h2 : nP D p = addOrderOf (hP D p) := by unfold nP; rw [if_neg hs]
    rw [h1] at h
    rw [h2, hf]
    have : (reps X p).card * addOrderOf (hP D p) ≤ 2 * D.R.n := by omega
    exact_mod_cast this
end Formalism.MainNotions.AuxBlock8.Pf
