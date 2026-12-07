-- Prove2me | solution 2 for GlobalTheory.PeriodChart.anti_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:37:57.562439+00:00
-- url     : https://prove2.me/submissions/2e9aac1f-c80c-44ef-ae96-1ae326eb0bd4

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_5b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsContraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Module
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PeriodChart
variable {g : ℕ}
theorem solution (Z : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) : anti Z z = Z *ᵥ star z := by 
  rfl
