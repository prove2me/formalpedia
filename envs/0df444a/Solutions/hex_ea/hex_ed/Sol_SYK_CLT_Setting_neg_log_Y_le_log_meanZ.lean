-- Prove2me | solution 1 for SYK.CLT.Setting.neg_log_Y_le_log_meanZ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:07:19.460839+00:00
-- url     : https://prove2.me/submissions/98ad18f5-6488-47fc-9026-0fb159c4b421

module
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Theorems.hex_4d.hex_d7.Thm_SYK_CLT_Setting_log_Z_nonneg
public import Theorems.hex_73.hex_52.Thm_SYK_CLT_Setting_log_Y_eq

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
theorem _root_.solution (β : ℝ) (n : ℕ) (g : CouplingSpace (S.N n) q) :
    -Real.log (S.Y β n g) ≤ Real.log (S.meanZ β n) := by
  rw [S.log_Y_eq]
  linarith [S.log_Z_nonneg β n g]
end SYK.CLT.Setting
