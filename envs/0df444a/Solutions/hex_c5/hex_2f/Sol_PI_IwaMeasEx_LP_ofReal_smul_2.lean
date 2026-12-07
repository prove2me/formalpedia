-- Prove2me | solution 2 for PI.IwaMeasEx.LP.ofReal_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:30:39.942623+00:00
-- url     : https://prove2.me/submissions/6492e40f-6aef-45c5-8cf6-3692c70f2eeb

import Definitions.hex_a9.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_TBlkEqTFMulProdTV
import Definitions.hex_1a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_EqSmulOfSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.LP
open MeasureTheory MeasureTheory.Measure Topology Set NumberField
open scoped ENNReal NNReal
open Formalism.MainNotions.S Formalism.MainNotions.BridgeLemma Formalism.L2.S.S7.WittLeviSubgroups PI.IwaMeasEx.AfT
theorem solution {α : Type} [MeasurableSpace α] (x : ℝ) (μ : Measure α) :
    ENNReal.ofReal x • μ = x.toNNReal • μ := by 
  first | rfl | exact map_smul _ _ _ | (ext; rfl) | (ext _ _; rfl)
