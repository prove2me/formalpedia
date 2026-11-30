-- Prove2me | Theorems.hex_1e.hex_0b.Thm_SYK_CLT_Setting_hermite_coefficient_Z_eq_integral_partialMulti
-- name    : SYK.CLT.Setting.hermite_coefficient_Z_eq_integral_partialMulti
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:42.30674+00:00
-- url     : https://prove2.me/theorems/1e0b9ffb-d314-554f-8f3e-915df84ecc69
-- title:
--   Setting: hermite coefficient Z eq integral partial Multi
-- statement:
--   The Setting construction uses the hermite coefficient Z eq integral partial Multi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionHigherDerivatives.lean#L285-L296
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionHigherDerivatives.lean#L285-L296

module
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_d9.hex_2b.Def_SYK_CLT_Chaos_PartitionDerivatives
public import Definitions.hex_e1.hex_1d.Def_SYK_CLT_Chaos_PartitionHigherDerivatives
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.Setting.hermite_coefficient_Z_eq_integral_partialMulti
    {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ)
    (α : InteractionIndex (S.N n) q → ℕ) :
    (∫ g, hermiteMulti α g * S.Z β n (WithLp.toLp 2 g)
      ∂gaussianCouplings (InteractionIndex (S.N n) q)) =
      ∫ g, partialMulti α
        (fun x => S.Z β n (WithLp.toLp 2 x)) g
      ∂gaussianCouplings (InteractionIndex (S.N n) q) := by sorry
