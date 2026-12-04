-- Prove2me | Theorems.hex_0e.hex_61.Thm_P2M_GlobalTheory_KerTie_intOff_pow__701e04c117cb
-- name    : P2M_GlobalTheory_KerTie_intOff_pow__701e04c117cb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:45:29.972563+00:00
-- url     : https://prove2.me/theorems/0e61c5f7-7ce0-511d-bc74-7d8dc1fd6485
-- title:
--   P2 M Global Theory Ker Tie int Off pow  701e04c117cb: P2 M Global Theory Ker Tie int Off pow  701e04c117cb
-- statement:
--   The P2 M Global Theory Ker Tie int Off pow  701e04c117cb construction uses the P2 M Global Theory Ker Tie int Off pow  701e04c117cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsIntegralOffPrimesMatrixStepEntryData.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/IsIntegralOffPrimesMatrixStepEntryData.lean#L13-L16

import Mathlib
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_e8.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NatCastMemOfPrimeDvdAbsNorm
import Definitions.hex_21.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAwayFromMovedLocalDatumStatement
import Definitions.hex_84.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnipotentLevelNilpotent
import Definitions.hex_6d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntOfHomAt
import Definitions.hex_d0.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepDatumBoundedAtTypePrime
import Definitions.hex_9c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntegralOffPrimesMatrixStepEntryData
import Theorems.hex_13.hex_ae.Thm_P2M_GlobalTheory_OmPhiInt_intOff_pow__6fe2bd90a4c9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.L2.DIV Classical
open GlobalTheory GlobalTheory.KerTie

theorem P2M_GlobalTheory_KerTie_intOff_pow__701e04c117cb {S : Finset ℕ} {z : ℂ} (h : IntOff S z) (n : ℕ) : IntOff S (z ^ n) := by sorry

alias «GlobalTheory».«KerTie».«intOff_pow'» := P2M_GlobalTheory_KerTie_intOff_pow__701e04c117cb
