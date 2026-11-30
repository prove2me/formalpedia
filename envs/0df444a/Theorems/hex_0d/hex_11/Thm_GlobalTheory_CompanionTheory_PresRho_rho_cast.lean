-- Prove2me | Theorems.hex_0d.hex_11.Thm_GlobalTheory_CompanionTheory_PresRho_rho_cast
-- name    : GlobalTheory.CompanionTheory.PresRho.rho_cast
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:28:35.052405+00:00
-- url     : https://prove2.me/theorems/0d11cde2-a14f-5aa0-8c83-623cd35f1893
-- title:
--   Pres Rho: rho cast
-- statement:
--   The Pres Rho construction uses the rho cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LoweringWordsSpan.lean#L107-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LoweringWordsSpan.lean#L107-L108

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_c7.hex_b4.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_VermaCoordEqZeroOfMemNPlusU
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_80.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleLoweringPowMemIdealStatement
import Definitions.hex_31.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatOfSimpleLoweringNilpotentStatement
import Definitions.hex_a4.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CasimirEqOfSingularWeightVectorStatement
import Definitions.hex_b9.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfLowExponentCasimirStatement
import Definitions.hex_20.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorMemLowSpanSupVermaStatement
import Definitions.hex_83.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowSpanInfIdealLeSquareSpanStatement
import Definitions.hex_05.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnihilatorSpannedByWeightVectorsStatement
import Definitions.hex_a3.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LoweringWordsSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GroundTheory.Automorphic.HarishChandra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.PresRho.rho_cast (a : Fin n) : ((rhoV n a : ℝ) : ℂ) = rhoVec n a := by sorry
