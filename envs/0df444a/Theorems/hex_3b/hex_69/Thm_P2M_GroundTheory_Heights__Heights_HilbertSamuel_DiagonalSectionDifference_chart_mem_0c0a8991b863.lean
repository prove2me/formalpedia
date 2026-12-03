-- Prove2me | Theorems.hex_3b.hex_69.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_chart_mem_0c0a8991b863
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_chart_mem_0c0a8991b863
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T01:14:52.841813+00:00
-- url     : https://prove2.me/theorems/3b697ddc-a083-52ce-9332-a3e818fb510b
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Diagonal Section Difference chart mem 0c0a8991b863: P2 M Ground Theory Heights  Heights Hilbert Samuel Diagonal Section Difference chart mem 0c0a8991
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Diagonal Section Difference chart mem 0c0a8991b863 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Diagonal Section Difference chart mem 0c0a8991b863 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDiagonalSectionDifference.lean#L82-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDiagonalSectionDifference.lean#L82-L119

import Mathlib
import Definitions.hex_3f.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDiagonalSectionDifference
import Definitions.hex_33.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsDimZero
import Definitions.hex_5b.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSerreGraded
import Definitions.hex_4e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMultigradedHilbertPolynomial
import Definitions.hex_84.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEventualPolynomial
import Definitions.hex_36.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftDegreePolynomial
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_e3.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_GradedSpanProducts
import Definitions.hex_56.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDiagonalSectionDifference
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.DiagonalSectionDifference
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
open Classical

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_chart_mem_0c0a8991b863 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) {x : Ω}
    (hx : x ∈ chartRingQ y c) :
    ∃ N : ℕ, 0 < N ∧ ∃ D : ℕ, ∀ e, D ≤ e → (N : Ω) * x * segre y c ^ e ∈ pc (sw y) e := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«DiagonalSectionDifference».«chart_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_chart_mem_0c0a8991b863
