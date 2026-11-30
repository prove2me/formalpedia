-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace.opCj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:50:32.62993+00:00
-- url     : https://prove2.me/submissions/be1d6e80-10e5-45f6-ad8d-2edd49171e6d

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
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace
theorem _root_.solution (A : H →L[ℂ] H) (x : Cj H) : opCj A x = toCj (A (ofCj x)) := rfl
end ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateHilbertSpace
