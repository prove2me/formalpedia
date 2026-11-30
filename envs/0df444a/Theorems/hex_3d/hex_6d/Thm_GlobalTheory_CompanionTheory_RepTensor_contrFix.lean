-- Prove2me | Theorems.hex_3d.hex_6d.Thm_GlobalTheory_CompanionTheory_RepTensor_contrFix
-- name    : GlobalTheory.CompanionTheory.RepTensor.contrFix
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:51:02.059593+00:00
-- url     : https://prove2.me/theorems/3d6dbf49-b9cf-4445-b9d4-6996082c6ef5
-- title:
--   Rep Tensor: contr Fix
-- statement:
--   The Rep Tensor construction uses the contr Fix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionFixed.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionFixed.lean#L49-L58

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_b7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RepTensor

theorem GlobalTheory.CompanionTheory.RepTensor.contrFix : PositivityTheory.Rg.BcB.F.Tail.PExp.ContrFix := by sorry
