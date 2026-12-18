-- Prove2me | solution 1 for OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-18T02:55:47.073472+00:00
-- url     : https://prove2.me/submissions/f780b8f1-a49d-47d1-bcdf-0b30d85df46e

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

theorem log_r (k) : Real.log (s.r k) = k * Real.log (s.r 1) := by
  rw [r_one, r_eq, Real.log_zpow]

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

theorem f_core {i} (hl : -cap ≤ i) (hh : i ≤ cap) :
    f s i = i * step s := by
  rw [f, dite_eq_right hh.not_gt, dite_eq_right hl.not_gt]

@[simp] theorem f_zero : f s 0 = 0 := by
  rw [f_core s (by decide) (by decide), Int.cast_zero, zero_mul]

end

end

section
noncomputable section

variable (s : Rate)

theorem L_pos (i) : 0 < L s i := exp_pos _

theorem L_rate (k : ℤ) (hk : (k*res).natAbs ≤ cap.toNat) :
    s.r k = L s (k*res) := by
  have := cap_pos
  apply log_injOn_pos (s.r_pos k) (L_pos ..)
  rw [L, log_exp, f_core s (i := k*res) (by omega) (by omega), s.log_r, step,
    Int.cast_mul, mul_assoc]
  rw [mul_div_cancel₀ _ (by norm_num [res] : (res:ℝ) ≠ 0)]

end
end

end OAI.NumberTheory.Beal.Rate.Ladder
end

section
-- module Solutions.OAIQ852BL.Beal_Rate_Pair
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

end Fits

namespace Fits

theorem home_q852_oai (s : Rate) (k : ℤ) (h : Box.homeOK k) :
    Fits s (s.r k) (.home k) := by
  simp only [Box.homeOK, decide_eq_true_eq] at h
  rw [L_rate s k h]
  exact rung ..

end Fits

end OAI.NumberTheory.Beal.Rate.Ladder
end
end

theorem solution : type_of% @OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852_oai := @OAI.NumberTheory.Beal.Rate.Ladder.Fits.home_q852_oai
