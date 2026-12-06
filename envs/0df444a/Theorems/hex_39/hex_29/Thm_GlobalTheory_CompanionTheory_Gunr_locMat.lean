-- Prove2me | Theorems.hex_39.hex_29.Thm_GlobalTheory_CompanionTheory_Gunr_locMat
-- name    : GlobalTheory.CompanionTheory.Gunr.locMat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T21:22:25.357517+00:00
-- url     : https://prove2.me/theorems/3929d2af-786d-5758-8438-19c89ca147fd
-- title:
--   Gunr: loc Mat
-- statement:
--   The Gunr construction uses the loc Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalMatrixIntegral.lean#L37-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalMatrixIntegral.lean#L37-L68

import Definitions.hex_c6.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_BasisSet
import Definitions.hex_6b.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalMatrixIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Gunr
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gunr
open scoped TensorProduct

theorem GlobalTheory.CompanionTheory.Gunr.locMat : LocMat := by sorry
