-- Prove2me | Theorems.hex_19.hex_dd.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_tdeg_oneE_inr
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.tdeg_oneE_inr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:26:20.74456+00:00
-- url     : https://prove2.me/theorems/19dd2bdf-a670-5364-ba82-7a882d424c60
-- title:
--   Surjection Onto H4: tdeg one E inr
-- statement:
--   The Surjection Onto H4 construction uses the tdeg one E inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraMapConeRing.lean#L223-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraMapConeRing.lean#L223-L224

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_92.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
variable (n d : ℕ)
variable {n d}
variable (K : Type) [Field K]
variable {K}

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.tdeg_oneE_inr (j : Fin d) : tdeg (oneE (Sum.inr j) : Gam n d) = 1 := by sorry
