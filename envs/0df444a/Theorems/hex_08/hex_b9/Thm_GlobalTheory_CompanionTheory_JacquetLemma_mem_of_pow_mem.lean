-- Prove2me | Theorems.hex_08.hex_b9.Thm_GlobalTheory_CompanionTheory_JacquetLemma_mem_of_pow_mem
-- name    : GlobalTheory.CompanionTheory.JacquetLemma.mem_of_pow_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:26:10.180531+00:00
-- url     : https://prove2.me/theorems/08b97981-e4ca-4ba7-b81f-3314f672ea19
-- title:
--   Jacquet Lemma: mem of pow mem
-- statement:
--   The Jacquet Lemma construction uses the mem of pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetFixedVectorLift.lean#L35-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetFixedVectorLift.lean#L35-L56

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_e1.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetHeckeCompatHoldsStatement
import Definitions.hex_fc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactFixedVectorProjectionStatement
import Definitions.hex_8d.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusTrivialOnLeviCompactStatement
import Definitions.hex_2d.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactGroupFiniteCosetReps
import Definitions.hex_9e.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetHeckeConditionHoldsStatement
import Definitions.hex_cb.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CentralStrictlyDominantExistsStatement
import Definitions.hex_37.hex_b1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsFixedLift
import Definitions.hex_c3.hex_ec.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_VecStab
import Definitions.hex_ca.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetFixedVectorLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JacquetLemma

theorem GlobalTheory.CompanionTheory.JacquetLemma.mem_of_pow_mem {Q : Type} [AddCommGroup Q] [Module ℂ Q] (S : Submodule ℂ Q)
    [FiniteDimensional ℂ S] (A : Module.End ℂ Q) (hA : Function.Injective A)
    (hS : ∀ x ∈ S, A x ∈ S) (j : ℕ) (w : Q) (hw : (A ^ j) w ∈ S) : w ∈ S := by sorry
