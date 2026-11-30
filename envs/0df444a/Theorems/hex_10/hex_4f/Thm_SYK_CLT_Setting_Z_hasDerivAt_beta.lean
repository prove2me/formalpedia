-- Prove2me | Theorems.hex_10.hex_4f.Thm_SYK_CLT_Setting_Z_hasDerivAt_beta
-- name    : SYK.CLT.Setting.Z_hasDerivAt_beta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:24.323045+00:00
-- url     : https://prove2.me/theorems/104f7112-b35d-551c-9e04-c149b6d8d7d3
-- title:
--   Setting: Z has Deriv At beta
-- statement:
--   The inverse-temperature derivative is the disorder derivative at β • g in direction g.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L127-L132
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L127-L132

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

theorem SYK.CLT.Setting.Z_hasDerivAt_beta {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ)
    (g : CouplingSpace (S.N n) q) :
    HasDerivAt (fun b => S.Z b n g) (fderiv ℝ (S.Z 1 n) (β • g) g) β := by sorry
