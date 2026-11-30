-- Prove2me | Theorems.hex_1c.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_multi_isRatSection_mul
-- name    : ReciprocityTheory.ChartRestriction.G.AI.I1.multi_isRatSection_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:10:45.127814+00:00
-- url     : https://prove2.me/theorems/1cf66799-e0f8-5280-8191-5e7d38e0674c
-- title:
--   I1: multi is Rat Section mul
-- statement:
--   The I1 construction uses the multi is Rat Section mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/MultiIsProjVarFOfRatDiv.lean#L19-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/MultiIsProjVarFOfRatDiv.lean#L19-L37

import Definitions.hex_73.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_Exists
import Definitions.hex_cb.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MultiIsProjVarFOfRatDiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]

theorem ReciprocityTheory.ChartRestriction.G.AI.I1.multi_isRatSection_mul {V : Ideal (MRingOver F ι)} (hV : V.IsPrime) {a b : K → ℤ}
    {f g f' g' : MRingOver F ι} (hs : IsRatSection V a f g) (hs' : IsRatSection V b f' g') :
    IsRatSection V (a + b) (f * f') (g * g') := by sorry
