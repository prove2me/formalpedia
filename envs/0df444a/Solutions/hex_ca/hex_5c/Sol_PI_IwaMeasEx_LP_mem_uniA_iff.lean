-- Prove2me | solution 1 for PI.IwaMeasEx.LP.mem_uniA_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:04:44.022255+00:00
-- url     : https://prove2.me/submissions/fdccf868-91df-4f88-bbb2-aa84d2ee7367

import Definitions.hex_a9.hex_8b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_TBlkEqTFMulProdTV
import Definitions.hex_1a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_EqSmulOfSub
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
variable {I : AutInst} {J : ℕ} (Fr : WittFrame I J) (c : Composition J)
namespace PI.IwaMeasEx.LP
theorem _root_.solution (x : I.GA) : x ∈ Fr.uniA c ↔ (∀ v, x.1 v ∈ uniV Fr c v) ∧ x.2 ∈ uniF Fr c := by
  constructor
  · intro h
    exact ⟨fun v => Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 h).2 v, (Subgroup.mem_inf.1 h).1⟩
  · rintro ⟨h1, h2⟩
    exact Subgroup.mem_inf.2 ⟨h2, Subgroup.mem_iInf.2 h1⟩
end PI.IwaMeasEx.LP
