-- Prove2me | solution 1 for Formalism.MainNotions.N.delta_invariants_of_local_package
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:38:20.666635+00:00
-- url     : https://prove2.me/submissions/54e2bdb4-d1c5-4370-bc70-3631e56f3cc0

import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_a3.hex_22.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_WachRestrictionOfLiftingPackage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions
namespace Formalism.MainNotions.N
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F) (h : Formalism.MainNotions.DeltaInvariantLattices.aux₃ D HW F Cm) : Formalism.MainNotions.DeltaInvariantLattices.p9L D.loc HW D.locA F := by
  intro l _ K s LL hg
  exact (h.1 l K s LL hg).2.2.2.2.2.2.2.2.1
end Formalism.MainNotions.N
