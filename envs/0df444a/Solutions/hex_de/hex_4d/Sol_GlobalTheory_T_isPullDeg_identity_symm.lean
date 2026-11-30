-- Prove2me | solution 1 for GlobalTheory.T.isPullDeg_identity_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:25:41.31129+00:00
-- url     : https://prove2.me/submissions/6115085b-258b-45ad-b3b7-f80b5632ed29

import Mathlib
import Definitions.hex_d1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullDegIdentitySymm
import Mathlib
import Definitions.hex_a7.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifBaseChangeSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_9c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullDegIdentitySymmStatement
import Theorems.hex_0c.hex_86.Thm_GlobalTheory_PullDegSymm_isPullDeg_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G.Out
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (D D' : DegPre R), IsPullDeg (RingHom.id R) D D' → Nonempty (IsPullDeg (RingHom.id R) D' D) := by
  first | exact @GlobalTheory.PullDegSymm.isPullDeg_symm | exact GlobalTheory.PullDegSymm.isPullDeg_symm | (intros; apply GlobalTheory.PullDegSymm.isPullDeg_symm <;> assumption)
end _root_.GlobalTheory.T
