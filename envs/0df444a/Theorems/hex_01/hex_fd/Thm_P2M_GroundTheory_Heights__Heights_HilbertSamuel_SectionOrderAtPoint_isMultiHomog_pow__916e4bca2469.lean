-- Prove2me | Theorems.hex_01.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_isMultiHomog_pow__916e4bca2469
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_isMultiHomog_pow__916e4bca2469
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:25:10.976748+00:00
-- url     : https://prove2.me/theorems/01fdad58-2bfe-585d-a9f0-309a7020e0e1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point is Multi Homog pow  916e4bca2469: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point is Multi Homog pow
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point is Multi Homog pow  916e4bca2469 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Order At Point is Multi Homog pow  916e4bca2469 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionOrderAtPoint.lean#L205-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionOrderAtPoint.lean#L205-L211

import Mathlib
import Definitions.hex_87.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionOrderAtPoint
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_33.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionOrderAtPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionOrderAtPoint
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_isMultiHomog_pow__916e4bca2469 {f : MRing ι} {d : K → ℕ} (hf : IsMultiHomog f d) (m : ℕ) :
    IsMultiHomog (f ^ m) (m • d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionOrderAtPoint».«isMultiHomog_pow'» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_isMultiHomog_pow__916e4bca2469
