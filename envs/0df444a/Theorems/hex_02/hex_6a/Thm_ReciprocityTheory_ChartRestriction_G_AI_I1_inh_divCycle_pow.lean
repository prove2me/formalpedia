-- Prove2me | Theorems.hex_02.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_inh_divCycle_pow
-- name    : ReciprocityTheory.ChartRestriction.G.AI.I1.inh_divCycle_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T09:54:49.695509+00:00
-- url     : https://prove2.me/theorems/026afc9d-ea65-4c8d-b14a-d3f9dd7dab38
-- title:
--   I1: inh div Cycle pow
-- statement:
--   The I1 construction uses the inh div Cycle pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/InhDivCycleOfSuppEmpty.lean#L124-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArithmeticIntersection/MultihomogeneousIdeals/InhDivCycleOfSuppEmpty.lean#L124-L141

import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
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
variable {R : Type*} [CommRing R]
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]

theorem ReciprocityTheory.ChartRestriction.G.AI.I1.inh_divCycle_pow (x : MRingOver F ι) (hx : x ≠ 0) [(Ideal.span {x}).IsPrime]
    (hrel : IsRelevant (Ideal.span {x})) (m : ℕ) :
    divCycle ⊥ (x ^ m) = Finsupp.single (Ideal.span {x}) m := by sorry
