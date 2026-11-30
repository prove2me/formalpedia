-- Prove2me | solution 1 for Formalism.MainNotions.TaylorLogMetric.AdmF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:38:06.057734+00:00
-- url     : https://prove2.me/submissions/99f40ef8-b918-4c7a-8331-e87729897b00

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Theorems.hex_ae.hex_0a.Thm_Formalism_MainNotions_TaylorLogMetric_first_hypothesis_of_lifting
import Theorems.hex_f1.hex_dd.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_first_hypothesis_of_lifting
import Theorems.hex_61.hex_29.Thm_Formalism_MainNotions_flipTwoThree_first_hypothesis_of_lifting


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
namespace _root_.Formalism.MainNotions.TaylorLogMetric
theorem _root_.solution {eps : ℝ} (Fm : FamP eps)
    (h : ∀ x (i : Fm.Ix x), UnusedSlot33.Conclusion1 (Fm.D x i)) : TaylorLogMetric.AdmF Fm := by
  intro x i
  exact TaylorLogMetric.first_hypothesis_of_lifting _ (h x i)
end _root_.Formalism.MainNotions.TaylorLogMetric
end Formalism.MainNotions.GlobalTheoryTheory
