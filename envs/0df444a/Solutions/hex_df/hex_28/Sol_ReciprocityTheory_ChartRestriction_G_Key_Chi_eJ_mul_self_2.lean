-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.Key.Chi.eJ_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:55:31.894335+00:00
-- url     : https://prove2.me/submissions/8383461d-8ec9-42a5-a72e-dfc8c764d812

import Definitions.hex_83.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_SpGenStatement
import Definitions.hex_7a.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_GenBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Key ReciprocityTheory.ChartRestriction.G.Key.Chi
variable {g : ℕ}
theorem solution (j : Fin g) : eJ j * eJ j = eJ j := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
