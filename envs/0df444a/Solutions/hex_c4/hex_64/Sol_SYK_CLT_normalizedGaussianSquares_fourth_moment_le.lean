-- Prove2me | solution 1 for SYK.CLT.normalizedGaussianSquares_fourth_moment_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:14:42.723338+00:00
-- url     : https://prove2.me/submissions/5ce4faf8-64ad-4667-a3aa-10c6cc835251

module
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_fc.hex_c4.Def_SYK_CLT_Quadratic_GaussianFourthMoment
public import Definitions.hex_34.hex_03.Def_SYK_Probability_IndependentMoments
public import Definitions.hex_e8.hex_b9.Def_SYK_CLT_Quadratic_IndependentFourthMoment
public import Theorems.hex_a8.hex_b9.Thm_SYK_CLT_normalizedGaussianSquares_fourth_moment

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK SYK.CLT
variable {ι : Type*} [Fintype ι]
namespace SYK.CLT
theorem _root_.solution
    (hcard : 0 < Fintype.card ι) :
    (∫ g : ι → ℝ,
      ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ *
        ∑ i : ι, centeredGaussianSquare (g i)) ^ 4
      ∂gaussianCouplings ι) ≤ 15 := by
  rw [normalizedGaussianSquares_fourth_moment hcard]
  have hM : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hcard
  have hMone : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  have hdiv : 12 / (Fintype.card ι : ℝ) ≤ 12 :=
    (div_le_iff₀ hM).2 (by nlinarith)
  linarith
end SYK.CLT
