-- Prove2me | solution 1 for SYK.CLT.Setting.Y_integrable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:07:33.968718+00:00
-- url     : https://prove2.me/submissions/12aa62e1-388d-4994-a58a-ec4a8cc3e2fa

module
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Theorems.hex_02.hex_77.Thm_SYK_CLT_Setting_Y_memLp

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
    Integrable (S.Y β n) (standardGaussianMeasure (S.N n) q) :=
  (S.Y_memLp β n).integrable (by norm_num)
end SYK.CLT.Setting
