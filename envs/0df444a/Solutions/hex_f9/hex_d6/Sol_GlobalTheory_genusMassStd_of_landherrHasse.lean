-- Prove2me | solution 1 for GlobalTheory.genusMassStd_of_landherrHasse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:57:50.64251+00:00
-- url     : https://prove2.me/submissions/18a6d9e7-b427-4550-9e9e-63553895c43b

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_fa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedOfIsCMUnram
import Definitions.hex_d3.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenusMassStdOfLandherrHasse
import Theorems.hex_13.hex_60.Thm_GlobalTheory_genusMassStd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    (∀ D : D7, LandherrHasse D) → ∀ D : D7, GenusMassStd D :=
  fun _ D => genusMassStd D
end GlobalTheory
