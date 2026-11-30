-- Prove2me | solution 1 for ProbabilityTheory.IndepFun.hasGaussianLaw_of_add_real
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:50:44.875862+00:00
-- url     : https://prove2.me/submissions/393984ea-4795-4ef6-afb5-80daaf000965

import Definitions.hex_49.hex_b3.Def_BrownianMotion_Gaussian_CovMatrix_F000_BM8fd8dc52
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Independence.CharacteristicFunction
import Theorems.hex_7b.hex_4e.Thm_ProbabilityTheory_IndepFun_hasLaw_gaussianReal_of_add
open MeasureTheory ProbabilityTheory Finset WithLp Complex
open scoped NNReal
open ProbabilityTheory
variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
variable [Finite ι]
variable {X Y : Ω → ℝ} {μX μY : ℝ} {vX vY : ℝ≥0}
theorem solution
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw (X + Y) P) (h : IndepFun X Y P) :
    HasGaussianLaw Y P := by
  have h1 : HasLaw X (gaussianReal _ _) P := ⟨hX.aemeasurable, hX.map_eq_gaussianReal⟩
  have h2 : HasLaw (X + Y) (gaussianReal _ _) P := ⟨hY.aemeasurable, hY.map_eq_gaussianReal⟩
  exact (h.hasLaw_gaussianReal_of_add h1 h2).hasGaussianLaw
