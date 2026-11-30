-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.HH.max_inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:46:14.352243+00:00
-- url     : https://prove2.me/submissions/d6d9cc1d-2815-4ee4-a2b3-6eeb00917044

import Definitions.hex_bf.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DifferentIdealMapNeBot
import Definitions.hex_63.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_HHInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.HH
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.MainNotions.S.Pv.HH
theorem _root_.solution {x : ℝ} (hx : 0 < x) : max 1 x⁻¹ = max 1 x / x := by
  rcases le_total 1 x with h | h
  · rw [max_eq_left (inv_le_one_of_one_le₀ h), max_eq_right h, div_self hx.ne']
  · rw [max_eq_right (one_le_inv₀ hx |>.2 h), max_eq_left h, one_div]
end Formalism.MainNotions.S.Pv.HH
