-- Prove2me | Theorems.hex_3b.hex_2f.Thm_SYK_CLT_Setting_sum_integral_Y_mul_sq_sub_one
-- name    : SYK.CLT.Setting.sum_integral_Y_mul_sq_sub_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:39.857569+00:00
-- url     : https://prove2.me/theorems/3b2f7dc6-4bf6-544b-97ee-0fe8f53cbf0f
-- title:
--   Setting: sum integral Y mul sq sub one
-- statement:
--   The normalized diagonal coefficient sum, including zero inverse temperature.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L358-L374
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L358-L374

module
public import Definitions.hex_e0.hex_30.Def_SYK_Analysis_Matrix_TraceExpDerivatives
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.Setting.sum_integral_Y_mul_sq_sub_one {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    (∑ I : InteractionIndex (S.N n) q,
      ∫ g : InteractionIndex (S.N n) q → ℝ,
        S.Y β n (WithLp.toLp 2 g) * (g I ^ 2 - 1)
          ∂gaussianCouplings (InteractionIndex (S.N n) q)) =
      β * deriv (fun b => Real.log (S.meanZ b n)) β := by sorry
