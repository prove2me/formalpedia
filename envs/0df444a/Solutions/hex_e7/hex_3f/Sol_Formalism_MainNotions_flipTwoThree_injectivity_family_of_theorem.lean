-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.injectivity_family_of_theorem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:27:47.898156+00:00
-- url     : https://prove2.me/submissions/5010c939-6446-4f87-9e7d-80e2464c7537

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Theorems.hex_b7.hex_da.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_fourth_hypothesis_of_lifting
import Theorems.hex_7d.hex_46.Thm_Formalism_MainNotions_flipTwoThree_fourth_hypothesis_of_lifting


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
namespace _root_.Formalism.MainNotions.flipTwoThree
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C : ℝ) (h : product_first_zeroth_parts.ConclusionOnFamily Fm C)
    (hS : SettingEventually Fm) : flipTwoThree.admF4 Fm := by
  obtain ⟨xa, ha⟩ := h
  obtain ⟨xb, hb⟩ := hS
  refine ⟨max xa xb, ?_⟩
  intro x hx hx1 i
  exact flipTwoThree.fourth_hypothesis_of_lifting _ (fun u => (ha x (le_trans (le_max_left _ _) hx) i u
    (hb x (le_trans (le_max_right _ _) hx) hx1 i u)).2.2.2.2.2.1)
end _root_.Formalism.MainNotions.flipTwoThree
end Formalism.MainNotions.GlobalTheoryTheory
