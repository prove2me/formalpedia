-- Prove2me | Theorems.hex_48.hex_29.Thm_GlobalTheory_CompanionTheory_OneSurjC_Pv_D_mem
-- name    : GlobalTheory.CompanionTheory.OneSurjC.Pv.D_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:45:40.16935+00:00
-- url     : https://prove2.me/theorems/482918a8-dcb8-5dcf-8ffe-8b7046552997
-- title:
--   Pv: D mem
-- statement:
--   The Pv construction uses the D mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L46-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SglMem.lean#L46-L54

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {K : DCx.{w} R}

theorem GlobalTheory.CompanionTheory.OneSurjC.Pv.D_mem {n : ℕ} {x : ∀ p q, K.X p q} (h : Pv K n x) : K.D x ∈ K.T n := by sorry
