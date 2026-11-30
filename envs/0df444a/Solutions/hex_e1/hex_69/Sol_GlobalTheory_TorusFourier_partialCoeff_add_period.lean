-- Prove2me | solution 1 for GlobalTheory.TorusFourier.partialCoeff_add_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:44:01.036603+00:00
-- url     : https://prove2.me/submissions/5ca39e21-df5c-4ecb-9d39-a756e9488448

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
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
  [MeasurableSpace W₁] [BorelSpace W₁] {μ₁ : Measure W₁} [μ₁.IsAddHaarMeasure]
omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [μ₁.IsAddHaarMeasure]
  [FiniteDimensional ℝ W₁] [BorelSpace W₁]
namespace GlobalTheory.TorusFourier
theorem _root_.solution (D₁ : Set W₁) (j : W₁ →ₗ[ℝ] W) {f : W → ℂ} (ν : W₁ →ₗ[ℝ] ℝ)
    {l : W} (hl : ∀ x, f (x + l) = f x) (b : W) :
    partialCoeff μ₁ D₁ j f ν (b + l) = partialCoeff μ₁ D₁ j f ν b := by
  unfold partialCoeff
  congr 1
  ext s
  rw [add_right_comm, hl]
end GlobalTheory.TorusFourier
