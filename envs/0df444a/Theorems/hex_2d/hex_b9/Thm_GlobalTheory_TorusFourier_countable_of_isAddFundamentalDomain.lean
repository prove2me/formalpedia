-- Prove2me | Theorems.hex_2d.hex_b9.Thm_GlobalTheory_TorusFourier_countable_of_isAddFundamentalDomain
-- name    : GlobalTheory.TorusFourier.countable_of_isAddFundamentalDomain
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:04:02.179711+00:00
-- url     : https://prove2.me/theorems/2db9fa60-246c-5a62-a131-8b00befc0e93
-- title:
--   Torus Fourier: countable of is Add Fundamental Domain
-- statement:
--   The Torus Fourier construction uses the countable of is Add Fundamental Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L114-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L114-L123

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]

theorem GlobalTheory.TorusFourier.countable_of_isAddFundamentalDomain {Γ : AddSubgroup W} {D : Set W}
    (hD : IsAddFundamentalDomain Γ D μ) (h0 : μ D ≠ 0) : Countable Γ := by sorry
