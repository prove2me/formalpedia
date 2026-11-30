-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.baseChange_preserves_unitary_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:46:55.925507+00:00
-- url     : https://prove2.me/submissions/574e7c16-21d8-4583-b3e2-4a5dddb3df47

import Definitions.hex_56.hex_03.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SubstitutionOfVariables
import Definitions.hex_98.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DworkExponentialRestrictions
import Theorems.hex_37.hex_9a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restSExp_of
import Theorems.hex_2c.hex_ad.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_kernel_expansion_of_restrictions
import Theorems.hex_71.hex_71.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_restSInt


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
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser')
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [hp : Fact p.Prime]
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (X : Sys p) (Y : Pend X) (hA : admitted D X Y) (hB : RestBeta p) (hG : RestGc p) :
    Conclusion1 D X Y :=
  kernel_expansion_of_restrictions D X Y hA (restSExp_of hB hG) (restSInt p)
end Formalism.MainNotions.FormalGroupSystem.Pf
