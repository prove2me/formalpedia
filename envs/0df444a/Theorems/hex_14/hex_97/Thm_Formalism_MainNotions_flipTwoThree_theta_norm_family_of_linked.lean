-- Prove2me | Theorems.hex_14.hex_97.Thm_Formalism_MainNotions_flipTwoThree_theta_norm_family_of_linked
-- name    : Formalism.MainNotions.flipTwoThree.theta_norm_family_of_linked
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:07:43.201052+00:00
-- url     : https://prove2.me/theorems/1497ee82-1c5f-5b23-8f0e-75b333b76a66
-- title:
--   flip Two Three: theta norm family of linked
-- statement:
--   The flip Two Three construction uses the theta norm family of linked property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L102-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/JointsF.lean#L102-L113

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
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

theorem Formalism.MainNotions.flipTwoThree.theta_norm_family_of_linked {eps : ℝ} (Fm : FamP eps) (C : ℝ) (h : TaylorLogMetric.ConclusionOnFamily Fm C)
    (hl : ∀ x (i : Fm.Ix x), ∃ δ : ℂ, TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice (Fm.D x i) (Fm.D x i).host.ccK δ ∧
      OmLink (Fm.D x i) (TaylorLogMetric.tor0 (Fm.D x i) (Fm.D x i).host.ccK δ)) : flipTwoThree.admF1 Fm := by sorry
