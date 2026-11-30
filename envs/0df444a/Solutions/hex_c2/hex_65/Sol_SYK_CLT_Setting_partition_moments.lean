-- Prove2me | solution 1 for SYK.CLT.Setting.partition_moments
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:05:35.952988+00:00
-- url     : https://prove2.me/submissions/8d0eb606-67c0-4e2c-a3c4-71106d99d74f

module
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Theorems.hex_ed.hex_5a.Thm_SYK_CLT_realPartitionFunction_moments


set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open scoped Matrix.Norms.Operator
open SYK SYK.CLT
attribute [instance] Setting.fintype Setting.decidableEq Setting.nonempty
open SYK.CLT.Setting
variable {q : ℕ} (S : Setting q)
namespace SYK.CLT.Setting
theorem _root_.solution (β : ℝ) (n : ℕ) :
    MemLp (S.Z β n) 2 (standardGaussianMeasure (S.N n) q) ∧
      Integrable (fun g ↦ Real.log (S.Z β n g)) (standardGaussianMeasure (S.N n) q) ∧
      0 < S.meanZ β n :=
  realPartitionFunction_moments (S.params n) (S.majorana n) β
end SYK.CLT.Setting
