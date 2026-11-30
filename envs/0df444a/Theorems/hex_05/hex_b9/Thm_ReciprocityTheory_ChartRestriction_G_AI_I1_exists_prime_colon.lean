-- Prove2me | Theorems.hex_05.hex_b9.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_exists_prime_colon
-- name    : ReciprocityTheory.ChartRestriction.G.AI.I1.exists_prime_colon
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:27:47.659067+00:00
-- url     : https://prove2.me/theorems/05b9f6e2-a772-5fa1-bb5c-d71877cb6456
-- title:
--   I1: exists prime colon
-- statement:
--   The I1 construction uses the exists prime colon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/CurveFilt.lean#L204-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/CurveFilt.lean#L204-L250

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

theorem ReciprocityTheory.ChartRestriction.G.AI.I1.exists_prime_colon {I : Ideal (MRingOver F ι)}
    (hI : I.IsHomogeneous (weightedHomogeneousSubmodule F (mw (ι := ι)))) (hIt : I ≠ ⊤) :
    ∃ (g : MRingOver F ι) (δ : K → ℕ), g ∈ weightedHomogeneousSubmodule F (mw (ι := ι)) δ ∧ g ∉ I ∧
      (I.colon {g}).IsPrime := by sorry
