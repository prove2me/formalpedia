-- Prove2me | solution 2 for GlobalTheory.UnfoldNormal.shear_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:40.31664+00:00
-- url     : https://prove2.me/submissions/f6c899c3-d3db-439f-80a0-20e2b95c6f8a

import Mathlib
import Definitions.hex_11.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NullMeasurableSetShearImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.UnfoldNormal
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]
theorem solution (N : Subgroup H) : shear N = shearEquiv ∘ Prod.map Subtype.val id := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
