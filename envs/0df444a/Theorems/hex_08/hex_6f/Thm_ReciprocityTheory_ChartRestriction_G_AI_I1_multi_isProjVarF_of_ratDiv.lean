-- Prove2me | Theorems.hex_08.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_multi_isProjVarF_of_ratDiv
-- name    : ReciprocityTheory.ChartRestriction.G.AI.I1.multi_isProjVarF_of_ratDiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:56:50.841095+00:00
-- url     : https://prove2.me/theorems/086f5361-901e-503f-8eab-a2f8d52afac2
-- title:
--   I1: multi is Proj Var F of rat Div
-- statement:
--   The I1 construction uses the multi is Proj Var F of rat Div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/MultiIsProjVarFOfRatDiv.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/MultiIsProjVarFOfRatDiv.lean#L11-L17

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

theorem ReciprocityTheory.ChartRestriction.G.AI.I1.multi_isProjVarF_of_ratDiv {V W : Ideal (MRingOver F ι)} {n : ℕ} {A : K → ℤ}
    {f g : MRingOver F ι} (hV : IsProjVarF V (n + 1)) (hs : IsRatSection V A f g)
    (hW : ratDiv V f g W ≠ 0) : IsProjVarF W n := by sorry
