-- Prove2me | Theorems.hex_03.hex_20.Thm_GlobalTheory_CompanionTheory_RepTensor_contr_left
-- name    : GlobalTheory.CompanionTheory.RepTensor.contr_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:29:45.085291+00:00
-- url     : https://prove2.me/theorems/032067b1-6304-5f26-b51a-91aa65d8a8a9
-- title:
--   Rep Tensor: contr left
-- statement:
--   The Rep Tensor construction uses the contr left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionFixed.lean#L19-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionFixed.lean#L19-L26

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

theorem GlobalTheory.CompanionTheory.RepTensor.contr_left {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : Module.End ℂ V) (l : Module.Dual ℂ W) (v : V ⊗[ℂ] W) :
    A (TensorProduct.rid ℂ V (LinearMap.lTensor V l v)) =
      TensorProduct.rid ℂ V (LinearMap.lTensor V l (TensorProduct.map A LinearMap.id v)) := by sorry
