-- Prove2me | Theorems.hex_3c.hex_93.Thm_GlobalTheory_MomOne_LiftChange_hf_add_left
-- name    : GlobalTheory.MomOne.LiftChange.hf_add_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:12:13.727072+00:00
-- url     : https://prove2.me/theorems/3c93a02e-f7f2-5916-918b-18d1b039894a
-- title:
--   Lift Change: hf add left
-- statement:
--   The Lift Change construction uses the hf add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmThetaOperatorInvariantOfLiftCongrOne.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CmThetaOperatorInvariantOfLiftCongrOne.lean#L30-L33

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_cf.hex_63.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_OpUConstMul
import Definitions.hex_37.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CmThetaOperatorInvariantOfLiftCongrOne
import Theorems.hex_4d.hex_7d.Thm_GlobalTheory_HeisOps_hf_add_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne Formalism.L2.Ker.JMB
open scoped ComplexConjugate BigOperators ComplexOrder
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.LiftChange
variable {g : ℕ}
open scoped ComplexConjugate BigOperators ComplexOrder
variable {g : ℕ}

theorem GlobalTheory.MomOne.LiftChange.hf_add_left (Hm : Matrix (Fin g) (Fin g) ℂ) (x x' y : Fin g → ℂ) :
    _root_.Formalism.L2.Ker.JMB.hf Hm (x + x') y = _root_.Formalism.L2.Ker.JMB.hf Hm x y + _root_.Formalism.L2.Ker.JMB.hf Hm x' y := by sorry
