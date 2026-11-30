-- Prove2me | Theorems.hex_24.hex_90.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneQuotientBound_pow_mem_0669c4cd3275
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneQuotientBound_pow_mem_0669c4cd3275
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:44:38.708666+00:00
-- url     : https://prove2.me/theorems/24906753-f328-5240-b775-ce76e540d634
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Quotient Bound pow mem 0669c4cd3275: P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Quotient Bound pow mem 0669c4cd3275
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Quotient Bound pow mem 0669c4cd3275 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Hyperplane Quotient Bound pow mem 0669c4cd3275 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHyperplaneQuotientBound.lean#L41-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHyperplaneQuotientBound.lean#L41-L54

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
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneQuotientBound_pow_mem_0669c4cd3275 {e : K → ℤ} {σ : Ω} (hσ : σ ∈ chartLatQ y e 1) (n : ℕ) :
    σ ^ n ∈ chartLatQ y ((n : ℤ) • e) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HyperplaneQuotientBound».«pow_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HyperplaneQuotientBound_pow_mem_0669c4cd3275
