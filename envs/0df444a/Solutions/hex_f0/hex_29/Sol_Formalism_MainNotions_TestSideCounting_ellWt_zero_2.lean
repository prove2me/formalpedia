-- Prove2me | solution 2 for Formalism.MainNotions.TestSideCounting.ellWt_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:13:47.897289+00:00
-- url     : https://prove2.me/submissions/0a917e6b-3c45-44dc-9022-285cb34d9520

import Definitions.hex_30.hex_a2.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestCloudBOfTwo
import Definitions.hex_97.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_LogSizeBoundLe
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
theorem solution (m : ℕ) : ellWt (0 : Fin (m + 1) → ℤ) = 0 := by 
  first | rfl | exact map_zero _
