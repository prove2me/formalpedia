-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.resc_dist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:50:57.412721+00:00
-- url     : https://prove2.me/submissions/42d63e02-f11c-435b-81b7-e7b7ef06e4e0

import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_42.hex_6e.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_NonemptyCoefficientFieldPrime
import Theorems.hex_38.hex_9b.Thm_Formalism_MainNotions_DIV_Inh_resc_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.MainNotions.ModuliIntegralCharts
variable (K : Type) [NormedField K] [IsUltrametricDist K] (s : ℝ) (hs : 0 < s)
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (x y : WithAbs (rescAbs K s hs)) : dist x y = ‖x.ofAbs - y.ofAbs‖ ^ s := by
  rw [dist_eq_norm, resc_norm]; rfl
end Formalism.MainNotions.DIV.Inh
