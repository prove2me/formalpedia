-- Prove2me | Theorems.hex_16.hex_99.Thm_SYK_CLT_Setting_meanZ_hasDerivAt
-- name    : SYK.CLT.Setting.meanZ_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:32:49.079139+00:00
-- url     : https://prove2.me/theorems/1699f989-ed24-595a-ae8a-1170e0ef3d93
-- title:
--   Setting: mean Z has Deriv At
-- statement:
--   Differentiating the finite Gaussian expectation is valid at every real inverse temperature.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L181-L216
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L181-L216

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

theorem SYK.CLT.Setting.meanZ_hasDerivAt {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ) :
    HasDerivAt (fun b => S.meanZ b n)
      (∫ g, deriv (fun b => S.Z b n g) β ∂standardGaussianMeasure (S.N n) q) β := by sorry
