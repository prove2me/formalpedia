-- Prove2me | Theorems.hex_0d.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_finrank_colon_step
-- name    : ReciprocityTheory.ChartRestriction.G.AI.I1.finrank_colon_step
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:26:59.083797+00:00
-- url     : https://prove2.me/theorems/0d9ff1fc-9f3a-535b-b6ec-07afaacedc3b
-- title:
--   I1: finrank colon step
-- statement:
--   The I1 construction uses the finrank colon step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/CurveFilt.lean#L77-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/CurveFilt.lean#L77-L110

import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_80.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurveFilt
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
variable [DecidableEq K]
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem ReciprocityTheory.ChartRestriction.G.AI.I1.finrank_colon_step {I : Ideal (MRingOver F ι)}
    (hI : I.IsHomogeneous (weightedHomogeneousSubmodule F (mw (ι := ι)))) {g : MRingOver F ι}
    {δ : K → ℕ} (hg : g ∈ weightedHomogeneousSubmodule F (mw (ι := ι)) δ) (hg0 : g ≠ 0) {d : K → ℕ}
    (hd : δ ≤ d) :
    Module.finrank F ↥(weightedHomogeneousSubmodule F (mw (ι := ι)) d ⊓
        (I ⊔ Ideal.span {g}).restrictScalars F) +
      Module.finrank F ↥(weightedHomogeneousSubmodule F (mw (ι := ι)) (d - δ) ⊓
        (I.colon {g}).restrictScalars F) =
      Module.finrank F ↥(weightedHomogeneousSubmodule F (mw (ι := ι)) d ⊓ I.restrictScalars F) +
      Module.finrank F ↥(weightedHomogeneousSubmodule F (mw (ι := ι)) (d - δ)) := by sorry
