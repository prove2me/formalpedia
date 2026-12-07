-- Prove2me | Theorems.hex_18.hex_87.Thm_GlobalTheory_CompanionTheory_GodementKFinC_sqs_mul
-- name    : GlobalTheory.CompanionTheory.GodementKFinC.sqs_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:07:47.538613+00:00
-- url     : https://prove2.me/theorems/18878d83-a1b6-5ffc-9bbd-4abd2c3ff100
-- title:
--   Godement KFin C: sqs mul
-- statement:
--   The Godement KFin C construction uses the sqs mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeKFixed.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeKFixed.lean#L48-L58

import Mathlib
import Definitions.hex_a0.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_TemperedDerivatives_StepsD
import Definitions.hex_05.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzStable
import Definitions.hex_d8.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeKFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Ad3.K Ad3.K.LC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementKFinC
open GlobalTheory.CompanionTheory.GodementSectionC

theorem GlobalTheory.CompanionTheory.GodementKFinC.sqs_mul (o : Matrix (Fin 3) (Fin 3) ℂ) (ho : o * oᴴ = 1) (X : M23) (r : Fin 2) :
    ∑ c, ‖(Matrix.of X * o) r c‖ ^ 2 = ∑ c, ‖X r c‖ ^ 2 := by sorry
