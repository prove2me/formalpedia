-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.theta_condition_family_of_linked
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:35:01.170614+00:00
-- url     : https://prove2.me/submissions/a4a1f599-6317-4844-9af3-a328721295c6

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Theorems.hex_8e.hex_26.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_second_hypothesis_of_lifting
import Theorems.hex_67.hex_d8.Thm_Formalism_MainNotions_flipTwoThree_second_hypothesis_of_lifting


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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C : ℝ)
    (hfree : ∀ x (i : Fm.Ix x), ThFree (Fm.D x i))
    (hT : ∀ x (i : Fm.Ix x), ExistsTwelfthRootCharacterThetaFamily (Fm.D x i) C) : flipTwoThree.admF2 Fm := by
  intro Cn
  refine ⟨C * (1 + Cn), 0, ?_⟩
  intro x _ _ i
  obtain ⟨δ, -, χ, -, e, hcl, hl⟩ := hT x i
  obtain ⟨-, hth, -⟩ := hcl
  exact flipTwoThree.second_hypothesis_of_lifting _ Cn C x _ e hth (hfree x i) hl
end _root_.Formalism.MainNotions.flipTwoThree
end Formalism.MainNotions.GlobalTheoryTheory
