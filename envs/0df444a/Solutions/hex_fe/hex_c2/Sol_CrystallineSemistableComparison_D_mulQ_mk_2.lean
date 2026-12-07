-- Prove2me | solution 2 for CrystallineSemistableComparison.D.mulQ_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:52:51.650231+00:00
-- url     : https://prove2.me/submissions/326d70c0-dcae-4bca-afff-14be5c3e5306

import Mathlib
import Definitions.hex_8e.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_MulQExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.D
variable {U : Type} [CommRing U]
theorem solution (a : U) (n : ℕ) (x : U) :
    mulQ a n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (a ^ n * x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
