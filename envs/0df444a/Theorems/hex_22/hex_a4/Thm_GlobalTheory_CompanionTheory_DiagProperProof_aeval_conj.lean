-- Prove2me | Theorems.hex_22.hex_a4.Thm_GlobalTheory_CompanionTheory_DiagProperProof_aeval_conj
-- name    : GlobalTheory.CompanionTheory.DiagProperProof.aeval_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:37:30.183355+00:00
-- url     : https://prove2.me/theorems/22a4fe63-8fc4-58cd-a811-09dad716b01b
-- title:
--   Diag Proper Proof: aeval conj
-- statement:
--   The Diag Proper Proof construction uses the aeval conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactOfBounded.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsCompactOfBounded.lean#L50-L55

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_57.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactOfBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiagProperProof
variable {n : ℕ}
local notation "θ" => thetaR (starRingEnd ℂ) _

theorem GlobalTheory.CompanionTheory.DiagProperProof.aeval_conj (p : GL (Fin n) ℂ) (A : Matrix (Fin n) (Fin n) ℂ) (f : ℂ[X]) :
    aeval (p.val * A * (p⁻¹ : GL (Fin n) ℂ).val) f = p.val * aeval A f * (p⁻¹ : GL (Fin n) ℂ).val := by sorry
