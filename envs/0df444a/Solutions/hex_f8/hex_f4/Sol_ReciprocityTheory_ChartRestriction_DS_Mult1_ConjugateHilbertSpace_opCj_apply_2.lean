-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace.opCj_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:37:25.050377+00:00
-- url     : https://prove2.me/submissions/e93e0f27-95c5-42b6-9b7e-21eb519916bb

import Mathlib
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_6d.hex_c3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JDichoA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ComplexConjugate
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
theorem solution (A : H →L[ℂ] H) (x : Cj H) : opCj A x = toCj (A (ofCj x)) := by 
  rfl
