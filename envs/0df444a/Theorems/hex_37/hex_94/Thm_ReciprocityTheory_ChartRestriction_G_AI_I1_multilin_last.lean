-- Prove2me | Theorems.hex_37.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_multilin_last
-- name    : ReciprocityTheory.ChartRestriction.G.AI.I1.multilin_last
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:10:37.690238+00:00
-- url     : https://prove2.me/theorems/3794c00a-7af5-5344-86b3-38ef5b9bfe5e
-- title:
--   I1: multilin last
-- statement:
--   The I1 construction uses the multilin last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/MultiIsProjVarFOfRatDiv.lean#L52-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/MultiIsProjVarFOfRatDiv.lean#L52-L62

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

theorem ReciprocityTheory.ChartRestriction.G.AI.I1.multilin_last {I : IFamily F ι} (hI : IsFieldIntersection I) {V : Ideal (MRingOver F ι)}
    {n : ℕ} (hV : IsProjVarF V (n + 1)) (L : Fin n → K → ℤ) (a b : K → ℤ) :
    I V (n + 1) (Fin.snoc (α := fun _ => K → ℤ) L (a + b)) =
      I V (n + 1) (Fin.snoc (α := fun _ => K → ℤ) L a) +
        I V (n + 1) (Fin.snoc (α := fun _ => K → ℤ) L b) := by sorry
