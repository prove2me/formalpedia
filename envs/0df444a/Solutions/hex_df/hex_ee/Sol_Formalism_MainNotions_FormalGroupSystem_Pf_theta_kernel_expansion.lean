-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.theta_kernel_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:23:20.879216+00:00
-- url     : https://prove2.me/submissions/0c0db8ea-5843-4490-b333-05f3c449cf1a

import Definitions.hex_2a.hex_fc.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TripleSumComm
import Definitions.hex_bb.hex_3f.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_BiadditiveSecondVariable
import Definitions.hex_45.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FrobeniusCongruenceWitt
import Definitions.hex_89.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SxMuAltInt
import Definitions.hex_d6.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CommonEigenvectorThird
import Theorems.hex_64.hex_18.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restGc
import Theorems.hex_ed.hex_fb.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_baseChange_preserves_unitary_of
import Theorems.hex_4e.hex_98.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restBeta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable (p : ℕ) [hp : Fact p.Prime]
variable {p}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (X : Sys p) (Y : Pend X) (hA : admitted D X Y) : Conclusion1 D X Y :=
  baseChange_preserves_unitary_of D X Y hA (restBeta p) (restGc p)
end Formalism.MainNotions.FormalGroupSystem.Pf
