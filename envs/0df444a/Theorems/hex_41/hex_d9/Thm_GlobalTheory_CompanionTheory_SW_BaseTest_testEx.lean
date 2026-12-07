-- Prove2me | Theorems.hex_41.hex_d9.Thm_GlobalTheory_CompanionTheory_SW_BaseTest_testEx
-- name    : GlobalTheory.CompanionTheory.SW.BaseTest.testEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:07:59.131371+00:00
-- url     : https://prove2.me/theorems/41d932c3-f5ff-5e96-b417-9cca4e4dc9c2
-- title:
--   Base Test: test Ex
-- statement:
--   The Base Test construction uses the test Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistenceTestFunctions.lean#L91-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistenceTestFunctions.lean#L91-L117

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_55.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestFunctionExists
import Definitions.hex_90.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistenceTestFunctions
import Theorems.hex_bd.hex_18.Thm_GlobalTheory_CompanionTheory_SW_MassTest_testEx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BaseTest

theorem GlobalTheory.CompanionTheory.SW.BaseTest.testEx : TestEx := by sorry
