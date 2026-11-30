-- Prove2me | Theorems.hex_2e.hex_14.Thm_SYK_CLT_Setting_Z_eq_traceExp
-- name    : SYK.CLT.Setting.Z_eq_traceExp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:32:35.330197+00:00
-- url     : https://prove2.me/theorems/2e1470bc-0bb7-5033-85f1-d3956bdd9157
-- title:
--   Setting: Z eq trace Exp
-- statement:
--   Express the CLT partition function as the real part of the normalized trace exponential.
--   This bridges `SYK.normalizedTrace`, used in the CLT definition, and
--   `SYK.MatrixAnalysis.normalizedTrace`, used by `traceExp`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L41-L47
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionDerivatives.lean#L41-L47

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

theorem SYK.CLT.Setting.Z_eq_traceExp {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ)
    (g : CouplingSpace (S.N n) q) :
    S.Z β n g =
      (MatrixAnalysis.traceExp ((-β) • S.disorderMatrix n g)).re := by sorry
