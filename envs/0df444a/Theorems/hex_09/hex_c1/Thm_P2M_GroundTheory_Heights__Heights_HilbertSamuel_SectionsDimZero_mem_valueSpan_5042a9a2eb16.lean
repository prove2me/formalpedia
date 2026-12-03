-- Prove2me | Theorems.hex_09.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_mem_valueSpan_5042a9a2eb16
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_mem_valueSpan_5042a9a2eb16
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T23:46:23.94096+00:00
-- url     : https://prove2.me/theorems/09c169c0-e86e-5c46-a785-4e68c45e9fd5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Dim Zero mem value Span 5042a9a2eb16: P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Dim Zero mem value Span 5042a9a2eb16
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Dim Zero mem value Span 5042a9a2eb16 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Sections Dim Zero mem value Span 5042a9a2eb16 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsDimZero.lean#L125-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionsDimZero.lean#L125-L156

import Mathlib
import Definitions.hex_fe.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionsDimZero
import Definitions.hex_17.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHilbFnValueSpan
import Definitions.hex_b1.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCoordCurveAlgebraic
import Definitions.hex_33.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsDimZero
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_mem_valueSpan_5042a9a2eb16 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (d : K → ℕ)
    (m : (Σ k, ι k) →₀ ℕ) (hm : ∀ k, _root_.GroundTheory.Heights₂.Heights.HilbertSamuel.SectionsDimZero.blockDeg m k ≤ d k) :
    monVal (rt y c) m * ∏ k, y ⟨k, c k⟩ ^ d k ∈ valueSpan y d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionsDimZero».«mem_valueSpan» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_mem_valueSpan_5042a9a2eb16
