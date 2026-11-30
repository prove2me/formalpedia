-- Prove2me | Theorems.hex_2b.hex_c7.Thm_SYK_CLT_Setting_norm_sq_hermiteDegreeProjection_le_rademacher_moment
-- name    : SYK.CLT.Setting.norm_sq_hermiteDegreeProjection_le_rademacher_moment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:55.935557+00:00
-- url     : https://prove2.me/theorems/2bc77658-5e5d-5422-b038-fd6bc49bce8a
-- title:
--   Setting: norm sq hermite Degree Projection le rademacher moment
-- statement:
--   The degree-`r` projection is controlled by the `r`-th Rademacher chaos moment.
--   This combines the Gaussian Hermite coefficient estimate with
--   `eq:even-sum-Rademacher-moment`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/HigherChaosProjection.lean#L109-L118
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/HigherChaosProjection.lean#L109-L118

module
public import Definitions.hex_b7.hex_39.Def_SYK_CLT_Chaos_Rademacher
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Definitions.hex_e1.hex_1d.Def_SYK_CLT_Chaos_PartitionHigherDerivatives
public import Definitions.hex_24.hex_ac.Def_SYK_CLT_Chaos_HigherChaosProjection
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Filter Asymptotics
open scoped Topology InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.Setting.norm_sq_hermiteDegreeProjection_le_rademacher_moment
    {q : ℕ} (S : Setting q) (β : ℝ) (n r : ℕ) :
    ‖hermiteDegreeProjection r (S.YGaussianLp β n)‖ ^ 2 ≤
      ((β ^ 2 * couplingScale (S.params n) ^ 2) ^ r /
        (r.factorial : ℝ)) *
        Rademacher.radE (S.N n)
          (fun ε => Rademacher.chaos (S.N n) q ε ^ r) := by sorry
