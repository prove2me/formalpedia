-- Prove2me | solution 1 for PI.IwaMeasEx.LP.ofReal_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:04:46.706572+00:00
-- url     : https://prove2.me/submissions/17eb4311-d1bb-42be-83d8-ef987bcea043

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
namespace PI.IwaMeasEx.LP
theorem _root_.solution {α : Type} [MeasurableSpace α] (x : ℝ) (μ : Measure α) :
    ENNReal.ofReal x • μ = x.toNNReal • μ := by
  rfl
end PI.IwaMeasEx.LP
