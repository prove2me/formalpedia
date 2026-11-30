-- Prove2me | Theorems.hex_13.hex_8b.Thm_QEC_Distillation_Triorthogonal_BH12Concatenation_bh12PathYieldFactor_eq_actualSuccess
-- name    : QEC.Distillation.Triorthogonal.BH12Concatenation.bh12PathYieldFactor_eq_actualSuccess
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T22:42:04.017453+00:00
-- url     : https://prove2.me/theorems/138bf8ff-f3d1-40c9-9050-ba4519e058b1
-- title:
--   BH12 Concatenation: bh12 Path Yield Factor eq actual Success
-- statement:
--   A path yield factor is the actual BH12 run success probability at its
--   stage parameter.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Triorthogonal/Concatenation.lean#L2271-L2281
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/Triorthogonal/Concatenation.lean#L2271-L2281

import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_ed.hex_1e.Def_QEC_Distillation_Triorthogonal_Protocol
import Definitions.hex_e8.hex_dc.Def_QEC_Distillation_Core_DependentBatch
import Definitions.hex_1b.hex_7b.Def_QEC_Distillation_Core_Overhead
import Definitions.hex_6b.hex_af.Def_QEC_Distillation_Triorthogonal_Concatenation
set_option autoImplicit false
noncomputable section
open QEC QEC.Distillation QEC.Distillation.Triorthogonal QEC.Distillation.Triorthogonal.BH12Concatenation
open Semantics
open BH12EvenFamily
open BH12NoisyInjection
open BH12Protocol
open Filter Topology

theorem QEC.Distillation.Triorthogonal.BH12Concatenation.bh12PathYieldFactor_eq_actualSuccess (q : Nat) (p : ErrorParameter)
    (z : Nat) (path : depthOutputPath q z) (stage : Fin z) :
    bh12PathYieldFactor q p z path stage =
      (bh12PathRun q p stage.1
        (bh12PathStage q z path stage)).successProbability := by sorry
