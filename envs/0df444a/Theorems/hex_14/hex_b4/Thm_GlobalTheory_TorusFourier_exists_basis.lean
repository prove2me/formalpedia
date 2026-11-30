-- Prove2me | Theorems.hex_14.hex_b4.Thm_GlobalTheory_TorusFourier_exists_basis
-- name    : GlobalTheory.TorusFourier.exists_basis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T08:00:57.224595+00:00
-- url     : https://prove2.me/theorems/14b45b4d-6d24-4e2e-9bb6-9ce48f9269dc
-- title:
--   Torus Fourier: exists basis
-- statement:
--   The Torus Fourier construction uses the exists basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L200-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L200-L202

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
omit [MeasurableSpace W] [BorelSpace W]

theorem GlobalTheory.TorusFourier.exists_basis (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ (n : ℕ) (ω : Basis (Fin n) ℝ W), Submodule.span ℤ (Set.range ω) = L := by sorry
