-- Prove2me | Theorems.hex_1c.hex_72.Thm_GlobalTheory_CompanionTheory_CassPush_pi_mul
-- name    : GlobalTheory.CompanionTheory.CassPush.pi_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:05:00.924321+00:00
-- url     : https://prove2.me/theorems/1c725140-bab0-5fa7-afc7-fe1828b0b066
-- title:
--   Cass Push: pi mul
-- statement:
--   The Cass Push construction uses the pi mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetVectorLiftDominant.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetVectorLiftDominant.lean#L14-L15

import Mathlib
import Definitions.hex_f3.hex_52.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_JointGeneralisedEigenvectors_IsJointGenEig
import Definitions.hex_fc.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactFixedVectorProjectionStatement
import Definitions.hex_9c.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactGroupFiniteCosetRepsStatement
import Definitions.hex_17.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetVectorLiftDominant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep PositivityTheory.SphericalProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CassPush
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.CassPush.pi_mul (π : Representation ℂ G V) (a b : G) (v : V) : π a (π b v) = π (a * b) v := by sorry
