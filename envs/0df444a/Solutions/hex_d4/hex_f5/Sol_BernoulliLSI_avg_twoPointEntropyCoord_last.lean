-- Prove2me | solution 1 for BernoulliLSI.avg_twoPointEntropyCoord_last
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:27:50.037136+00:00
-- url     : https://prove2.me/submissions/412d3ede-7acb-42c6-b511-5830a502b23a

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
import Theorems.hex_ec.hex_d5.Thm_BernoulliLSI_twoPointEntropyLast_hsq_eq
import Theorems.hex_90.hex_b2.Thm_BernoulliLSI_twoPointEntropyCoord_last_eq_twoPointEntropyLast

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
namespace BernoulliLSI
theorem _root_.solution {n : ℕ} (h : (Fin (n+1) → Bool) → ℝ) (ε' : Fin n → Bool) :
    (twoPointEntropyCoord (Fin.last n) h (Fin.snoc ε' true) +
     twoPointEntropyCoord (Fin.last n) h (Fin.snoc ε' false)) / 2 =
    twoPointEntropyLast (fun ε => (h ε)^2) ε' := by
  rw [twoPointEntropyCoord_last_eq_twoPointEntropyLast h ε' true]
  rw [twoPointEntropyCoord_last_eq_twoPointEntropyLast h ε' false]
  rw [twoPointEntropyLast_hsq_eq]
  ring
end BernoulliLSI
