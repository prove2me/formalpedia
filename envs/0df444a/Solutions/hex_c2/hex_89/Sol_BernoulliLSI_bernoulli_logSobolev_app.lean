-- Prove2me | solution 1 for BernoulliLSI.bernoulli_logSobolev_app
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:31:58.320668+00:00
-- url     : https://prove2.me/submissions/253e4b4e-c314-4ec1-86d6-117d2083d062

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Function.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
import Theorems.hex_b7.hex_16.Thm_BernoulliLSI_bernoulli_logSobolev
import Theorems.hex_42.hex_8e.Thm_BernoulliLSI_continuous_rademacherSumProd
import Theorems.hex_a9.hex_a6.Thm_BernoulliLSI_entropy_bernoulli_eq_rademacher
import Theorems.hex_53.hex_2c.Thm_BernoulliLSI_gradient_eq_sum_shifted
import Theorems.hex_43.hex_8e.Thm_BernoulliLSI_entropy_map_eq
import Theorems.hex_9d.hex_4f.Thm_EfronSteinApp_CompactlySupportedSmooth_continuous


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
open EfronSteinApp GaussianPoincare
namespace BernoulliLSI
theorem _root_.solution {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) (n : ℕ) :
    LogSobolev.entropy (rademacherLaw (n + 1)).toMeasure (fun x => (f x)^2) ≤
    (1/2) * ∑ i : Fin (n + 1), ∫ x,
        (f (rademacherSumProd (n + 1) x) - f (rademacherSumShifted (n + 1) i x))^2
          ∂rademacherProductMeasure (n + 1) := by
  -- Step 1: Transfer entropy from rademacherLaw to rademacherProductMeasure
  rw [entropy_map_eq hf.continuous]
  -- Step 2: Transfer from rademacherProductMeasure to bernoulliUniform via toRademacher
  have hg_cont : Continuous (fun x => f (rademacherSumProd (n + 1) x)) :=
    hf.continuous.comp (continuous_rademacherSumProd (n + 1))
  rw [← entropy_bernoulli_eq_rademacher hg_cont]
  -- Step 3: Apply the discrete Bernoulli log-Sobolev inequality
  have hbound := bernoulli_logSobolev (n + 1)
    (fun ε => f (rademacherSumProd (n + 1) (toRademacher ε)))
  -- Step 4: Transform the RHS to the sum of squared differences
  calc LogSobolev.entropy (bernoulliUniform (n + 1))
        (fun ε => (f (rademacherSumProd (n + 1) (toRademacher ε)))^2)
      ≤ (1/2) * ∫ ε, gradientNormSq (n + 1)
          (fun ε' => f (rademacherSumProd (n + 1) (toRademacher ε'))) ε
          ∂(bernoulliUniform (n + 1)) := hbound
    _ = (1/2) * ∑ i : Fin (n + 1), ∫ x,
          (f (rademacherSumProd (n + 1) x) - f (rademacherSumShifted (n + 1) i x))^2
            ∂rademacherProductMeasure (n + 1) := by
        rw [gradient_eq_sum_shifted hf.continuous]
end BernoulliLSI
