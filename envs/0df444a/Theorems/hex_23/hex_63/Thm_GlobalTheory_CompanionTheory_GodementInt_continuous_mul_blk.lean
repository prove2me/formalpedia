-- Prove2me | Theorems.hex_23.hex_63.Thm_GlobalTheory_CompanionTheory_GodementInt_continuous_mul_blk
-- name    : GlobalTheory.CompanionTheory.GodementInt.continuous_mul_blk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:29.477145+00:00
-- url     : https://prove2.me/theorems/23630a95-7545-5590-bdd4-82988484ec4a
-- title:
--   Godement Int: continuous mul blk
-- statement:
--   The Godement Int construction uses the continuous mul blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableUnipotentFourierIntegral.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableUnipotentFourierIntegral.lean#L7-L12

import Mathlib
import Definitions.hex_ac.hex_c4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_StSmooth
import Definitions.hex_d2.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableUnipotentFourierIntegral
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementInt

theorem GlobalTheory.CompanionTheory.GodementInt.continuous_mul_blk :
    Continuous (fun p : Ad3.LR.M22 × (Fin 2 → ℝ) =>
      (Matrix.of.symm (Matrix.of p.1 * Ad3.LR.blk p.2) : Ad3.LR.M23)) := by sorry
