-- Prove2me | Theorems.hex_09.hex_00.Thm_GlobalTheory_CompanionTheory_JSInfStep_pFin_sInf
-- name    : GlobalTheory.CompanionTheory.JSInfStep.pFin_sInf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:54:49.404848+00:00
-- url     : https://prove2.me/theorems/0900b26e-d595-5767-9e28-2e0f2e6efd47
-- title:
--   JSInf Step: p Fin s Inf
-- statement:
--   The JSInf Step construction uses the p Fin s Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSInf.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSInf.lean#L30-L30

import Mathlib
import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_16.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSInf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep PositivityTheory.jumpWindows
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JSInfStep
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]

theorem GlobalTheory.CompanionTheory.JSInfStep.pFin_sInf (x : Cinf E) : pFin E (sInf E x) = 0 := by sorry
