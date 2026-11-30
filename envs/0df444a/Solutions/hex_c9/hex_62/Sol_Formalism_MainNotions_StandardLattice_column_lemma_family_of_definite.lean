-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.column_lemma_family_of_definite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:18:01.325152+00:00
-- url     : https://prove2.me/submissions/dbc3d84d-dc2c-4aee-922a-84e09b3b2181

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Theorems.hex_0b.hex_1d.Thm_Formalism_MainNotions_StandardLattice_column_lemma_of_definite_form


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
namespace _root_.Formalism.MainNotions.StandardLattice
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C₄ C₅ : ℝ) (h : UnusedSlot33.ConclusionOnFamily Fm C₄ C₅)
    (hD : ∀ x (i : Fm.Ix x), Gram0Def (Fm.D x i)) : StandardLattice.FamilyLevelConditionAdmitted Fm := by
  intro x hx i
  exact StandardLattice.column_lemma_of_definite_form _ _ (h x hx i).2.2.2.2.2.2.2.1 (hD x i)
end _root_.Formalism.MainNotions.StandardLattice
end Formalism.MainNotions.GlobalTheoryTheory
