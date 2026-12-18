-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Rate.Ladder.Fits.lit_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:58:32.172056+00:00
-- url     : https://prove2.me/submissions/bc2737be-1992-4f8b-b90c-825e379be3d9

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_0a.hex_3d.Def_OAIQ852BL006
import Theorems.hex_34.hex_40.Thm_OAI_NumberTheory_Beal_Rate_Ladder_Fits_zero_q852

section
-- module Solutions.OAIQ852BL.Beal_Rate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Beal

open Filter
open scoped Topology

noncomputable section

namespace Rate

variable (s : Rate)

theorem r_one : s.r 1 = s.base := by rw [r_eq, zpow_one]
theorem log_big' : 10^30 ≤ Real.log (s.r 1) := s.r_one ▸ s.log_big

end Rate

end

end OAI.NumberTheory.Beal
end
end

section
-- module Solutions.OAIQ852BL.Beal_Rate_Ladder
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Beal.Rate.Ladder

open Real

section

noncomputable section

variable (s : Rate)

theorem step_big : 10^24 ≤ step s := by
  have hr : (res : ℝ) = 10^6 := by norm_num [res]
  rw [step, hr, le_div_iff₀ (by positivity : (0 : ℝ) < 10^6)]
  simpa only [← pow_add] using s.log_big'

theorem one_le_step : 1 ≤ step s := (by norm_num : (1 : ℝ) ≤ 10^24).trans (step_big s)

theorem seam : 2 * ((cap:ℝ) * step s) ≤ exp (step s) := by
  have h0 : 0 ≤ step s := zero_le_one.trans (one_le_step s)
  have hB : 4 * (cap:ℝ) ≤ step s :=
    (show 4 * (cap:ℝ) ≤ 10^24 by norm_num [cap]).trans (step_big s)
  linarith [mul_le_mul_of_nonneg_right hB h0,
    Real.quadratic_le_exp_of_nonneg h0]

theorem f_core {i} (hl : -cap ≤ i) (hh : i ≤ cap) :
    f s i = i * step s := by
  rw [f, dite_eq_right hh.not_gt, dite_eq_right hl.not_gt]

@[simp] theorem f_zero : f s 0 = 0 := by
  rw [f_core s (by decide) (by decide), Int.cast_zero, zero_mul]

theorem f_one : f s 1 = step s := by
  rw [f_core s (by decide) (by decide), Int.cast_one, one_mul]

end

end

section
noncomputable section

variable (s : Rate)

theorem L_zero : L s 0 = 1 := by rw [L, f_zero, exp_zero]

theorem L_one_big : 10^30 ≤ L s 1 := by
  rw [L, f_one]
  refine le_trans ?_ (seam s)
  have hc : 0 ≤ (cap : ℝ) := by exact_mod_cast cap_pos.le
  calc
    _ ≤ 2 * ((cap : ℝ) * 10^24) := by norm_num [cap]
    _ ≤ _ := by gcongr; exact step_big s

end
end

end OAI.NumberTheory.Beal.Rate.Ladder
end

section
-- module Solutions.OAIQ852BL.Beal_Rate_Pair
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Internal interval arithmetic lemmas for the rates tactic. -/

section

namespace OAI.NumberTheory.Beal.Rate.Ladder

open Real

-- Parameter order here fixed for direct proof term construction.
namespace Fits

variable (s : Rate)

theorem rung (i) : Fits s (L s i) (.rung i) := ⟨le_rfl, le_rfl⟩
theorem one : Fits s 1 .one := by rw [← L_zero s]; exact rung ..

end Fits

namespace Fits

variable {s : Rate}

theorem lit_q852_oai (s : Rate) (n : ℕ) : Fits s n (Box.lit n) := by
  unfold Box.lit
  simp only [beq_iff_eq]
  split
  · next h => rw [h, Nat.cast_zero]; exact zero_q852 _
  next h0 =>
  split
  · next h => rw [h, Nat.cast_one]; exact one _
  have hlo : U.B s (-(n : ℝ)) (.neg 0) := by
    simpa only [U.B, L_zero, neg_le_neg_iff] using
      (show 1 ≤ (n : ℝ) by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0)
  split
  · next h =>
      have : (n : ℝ) ≤ 10^30 := by
        exact_mod_cast (show n ≤ 10^30 from h)
      exact ⟨hlo, this.trans (L_one_big s)⟩
  exact ⟨hlo, trivial⟩

end Fits

end OAI.NumberTheory.Beal.Rate.Ladder
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Rate.Ladder.Fits.lit_q852_oai := @OAI.NumberTheory.Beal.Rate.Ladder.Fits.lit_q852_oai
