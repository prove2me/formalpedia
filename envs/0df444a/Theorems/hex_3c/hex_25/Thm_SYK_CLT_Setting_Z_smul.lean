-- Prove2me | Theorems.hex_3c.hex_25.Thm_SYK_CLT_Setting_Z_smul
-- name    : SYK.CLT.Setting.Z_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:32:36.516808+00:00
-- url     : https://prove2.me/theorems/3c252658-7260-5ad3-8fc7-d03fee2f2a88
-- title:
--   Setting: Z smul
-- statement:
--   Scaling the disorder is the same as scaling the real inverse temperature.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L63-L68
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L63-L68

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

theorem SYK.CLT.Setting.Z_smul {q : ℕ} (S : Setting q) (β t : ℝ) (n : ℕ)
    (g : CouplingSpace (S.N n) q) :
    S.Z β n (t • g) = S.Z (t * β) n g := by sorry
