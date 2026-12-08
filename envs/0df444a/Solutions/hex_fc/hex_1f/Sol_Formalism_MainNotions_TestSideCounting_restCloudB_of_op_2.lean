-- Prove2me | solution 2 for Formalism.MainNotions.TestSideCounting.restCloudB_of_op
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T06:39:13.757173+00:00
-- url     : https://prove2.me/submissions/5bbe6075-d1fc-43c1-91f4-1ed6a1ba0b2f

import Definitions.hex_30.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfTwo
import Definitions.hex_97.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_LogSizeBoundLe
import Theorems.hex_0a.hex_fd.Thm_Formalism_MainNotions_TestSideCounting_restSize
import Theorems.hex_20.hex_ad.Thm_Formalism_MainNotions_TestSideCounting_restCloudB_of_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (hop : RestTSOp D CLa Ck Crk Cdeg) :
    RestCloudB D CLa Ck Crk Cdeg :=
  restCloudB_of_two D CLa Ck Crk Cdeg hop restSize
end Formalism.MainNotions.TestSideCounting
