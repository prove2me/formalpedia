-- Prove2me | Theorems.hex_00.hex_04.Thm_P2M_GlobalTheory_CompanionTheory_RepTensor_mem_fixed_iff__36733474a7ed
-- name    : P2M_GlobalTheory_CompanionTheory_RepTensor_mem_fixed_iff__36733474a7ed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:36:28.763937+00:00
-- url     : https://prove2.me/theorems/00049e3b-c137-5229-bf8f-a136b114ddf7
-- title:
--   P2 M Global Theory Companion Theory Rep Tensor mem fixed iff  36733474a7ed: P2 M Global Theory Companion Theory Rep Tensor mem fixed iff  36733474a7ed
-- statement:
--   The P2 M Global Theory Companion Theory Rep Tensor mem fixed iff  36733474a7ed construction uses the P2 M Global Theory Companion Theory Rep Tensor mem fixed iff  36733474a7ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionFixed.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionFixed.lean#L37-L47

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

theorem P2M_GlobalTheory_CompanionTheory_RepTensor_mem_fixed_iff__36733474a7ed {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {K : Subgroup G} {v : V} :
    v ∈ fixed ρ K ↔ ∀ k ∈ K, ρ k v = v := by sorry

alias «GlobalTheory».«CompanionTheory».«RepTensor».«mem_fixed_iff'» := P2M_GlobalTheory_CompanionTheory_RepTensor_mem_fixed_iff__36733474a7ed
