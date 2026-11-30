-- Prove2me | Theorems.hex_0a.hex_37.Thm_SYK_CLT_Setting_integral_Z_mul_sq_sub_one_ibp
-- name    : SYK.CLT.Setting.integral_Z_mul_sq_sub_one_ibp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:31.692668+00:00
-- url     : https://prove2.me/theorems/0a372241-c007-5a24-994a-9cd126b915a3
-- title:
--   Setting: integral Z mul sq sub one ibp
-- statement:
--   Gaussian integration by parts gives E[Z(g_I² - 1)] = E[g_I ∂_I Z].
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L270-L311
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L270-L311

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

theorem SYK.CLT.Setting.integral_Z_mul_sq_sub_one_ibp {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (I : InteractionIndex (S.N n) q) :
    (∫ g : InteractionIndex (S.N n) q → ℝ,
      S.Z β n (WithLp.toLp 2 g) * (g I ^ 2 - 1)
        ∂gaussianCouplings (InteractionIndex (S.N n) q)) =
    ∫ g : InteractionIndex (S.N n) q → ℝ,
      g I * coordDeriv I (fun x => S.Z β n (WithLp.toLp 2 x)) g
        ∂gaussianCouplings (InteractionIndex (S.N n) q) := by sorry
