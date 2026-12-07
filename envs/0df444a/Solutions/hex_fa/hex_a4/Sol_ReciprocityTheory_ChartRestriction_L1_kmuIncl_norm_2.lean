-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.L1.kmuIncl_norm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:14.484867+00:00
-- url     : https://prove2.me/submissions/d602da59-a1cb-4508-9c2f-f87ec10e0324

import Mathlib
import Definitions.hex_7d.hex_5a.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ExistsExtendEndomorphismFractions
import Definitions.hex_de.hex_ef.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_KmuInclDenseRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open Formalism.L2.Th1.CM
variable (l : ℕ) [Fact l.Prime]
theorem solution (x : Kmu l) : ‖kmuIncl l x‖ = ‖x‖ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
