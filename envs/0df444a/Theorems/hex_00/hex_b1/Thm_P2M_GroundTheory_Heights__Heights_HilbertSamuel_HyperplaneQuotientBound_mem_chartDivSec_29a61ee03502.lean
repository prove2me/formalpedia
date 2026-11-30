-- Prove2me | Theorems.hex_00.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneQuotientBound_mem_chartDivSec_29a61ee03502
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneQuotientBound_mem_chartDivSec_29a61ee03502
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:44:44.088544+00:00
-- url     : https://prove2.me/theorems/00b1b5a7-3cfb-59ad-9b78-5e0b9c7e5a22
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Quotient Bound mem chart Div Sec 29a61ee03502: P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Quotient Bound mem chart Div
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Quotient Bound mem chart Div Sec 29a61ee03502 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Quotient Bound mem chart Div Sec 29a61ee03502 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHyperplaneQuotientBound.lean#L95-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHyperplaneQuotientBound.lean#L95-L105

import Mathlib
import Definitions.hex_35.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHyperplaneQuotientBound
import Definitions.hex_fe.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHyperplaneRegularSection
import Definitions.hex_3f.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDiagonalSectionDifference
import Definitions.hex_fb.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionLatticeFinite
import Definitions.hex_92.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartDenominator
import Definitions.hex_79.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHyperplaneSectionBound
import Definitions.hex_de.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHyperplaneQuotientBound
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
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.HyperplaneQuotientBound
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
  {y : (Σ k, ι k) → Ω}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneQuotientBound_mem_chartDivSec_29a61ee03502 {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (b : K → ℤ) (s : chartLatQ y b 1) :
    s ∈ chartDivSec y c b ↔ (s : Ω) / (∏ k, y ⟨k, c k⟩) ∈ chartLatQ y (b - 1) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HyperplaneQuotientBound».«mem_chartDivSec» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneQuotientBound_mem_chartDivSec_29a61ee03502
