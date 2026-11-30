-- Prove2me | Theorems.hex_21.hex_4c.Thm_SYK_CLT_Setting_inner_offDiagonal_secondChaos_eq_zero
-- name    : SYK.CLT.Setting.inner_offDiagonal_secondChaos_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:58.980827+00:00
-- url     : https://prove2.me/theorems/214cb7b9-5969-5dfd-a2a6-54a51ed69173
-- title:
--   Setting: inner off Diagonal second Chaos eq zero
-- statement:
--   Off-diagonal second-chaos Hermite coefficients of `Y_N` vanish.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionSymmetry.lean#L367-L372
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionSymmetry.lean#L367-L372

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.Setting.inner_offDiagonal_secondChaos_eq_zero {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (I J : InteractionIndex (S.N n) q) (hIJ : I ≠ J) :
    ⟪hermiteLp (Pi.single I 1 + Pi.single J 1), S.YGaussianLp β n⟫_ℝ = 0 := by sorry
