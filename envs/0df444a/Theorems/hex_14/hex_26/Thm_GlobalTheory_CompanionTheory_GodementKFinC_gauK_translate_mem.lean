-- Prove2me | Theorems.hex_14.hex_26.Thm_GlobalTheory_CompanionTheory_GodementKFinC_gauK_translate_mem
-- name    : GlobalTheory.CompanionTheory.GodementKFinC.gauK_translate_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:05:26.581437+00:00
-- url     : https://prove2.me/theorems/1426bdaa-0429-5702-b5ee-ee06c62d6b54
-- title:
--   Godement KFin C: gau K translate mem
-- statement:
--   The Godement KFin C construction uses the gau K translate mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeKFixed.lean#L69-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerivativeKFixed.lean#L69-L108

import Mathlib
import Definitions.hex_a0.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_TemperedDerivatives_StepsD
import Definitions.hex_05.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzStable
import Definitions.hex_d8.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeKFixed
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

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

theorem GlobalTheory.CompanionTheory.GodementKFinC.gauK_translate_mem (k : ℕ) (o : Matrix (Fin 3) (Fin 3) ℂ) (ho : o * oᴴ = 1) :
    (fun p : M23 × (Fin 2 → ℂ) => gauK k (Matrix.of.symm (Matrix.of p.1 * o), p.2)) ∈
      spP (2 * k - 2) (4 * k - 4) := by sorry
