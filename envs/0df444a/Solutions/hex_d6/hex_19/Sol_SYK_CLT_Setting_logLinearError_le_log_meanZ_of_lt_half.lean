-- Prove2me | solution 1 for SYK.CLT.Setting.logLinearError_le_log_meanZ_of_lt_half
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:14:30.969438+00:00
-- url     : https://prove2.me/submissions/c1b5d380-e7ff-4843-8a58-2c5cc9982e80

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_5e.hex_01.Def_SYK_CLT_Log_Taylor
public import Theorems.hex_ea.hex_ed.Thm_SYK_CLT_Setting_neg_log_Y_le_log_meanZ


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (g : CouplingSpace (S.N n) q)
    (hhalf : S.Y β n g < (1 / 2 : ℝ)) :
    S.logLinearError β n g ≤ Real.log (S.meanZ β n) := by
  unfold Setting.logLinearError
  linarith [S.neg_log_Y_le_log_meanZ β n g]
end Setting
end SYK.CLT
