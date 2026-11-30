-- Prove2me | solution 1 for TunnellMap.GloballyRanked.DAState.initial_valid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:12:18.031861+00:00
-- url     : https://prove2.me/submissions/46587ca8-6616-40b3-a313-f156b177dfe9

import Definitions.hex_c3.hex_cb.Def_TunnellMap_DeferredAcceptanceAlgorithm
import Definitions.hex_2d.hex_31.Def_TunnellMap_DeferredAcceptanceCorrectness
import Theorems.hex_a1.hex_e6.Thm_TunnellMap_GloballyRanked_finalPartner_mem_proposalTargets
import Theorems.hex_fd.hex_e1.Thm_TunnellMap_GloballyRanked_insertEquiv_at_left
import Theorems.hex_21.hex_72.Thm_TunnellMap_GloballyRanked_insertEquiv_symm_at_right
import Theorems.hex_63.hex_99.Thm_TunnellMap_GloballyRanked_length_preferenceList
import Theorems.hex_2f.hex_25.Thm_TunnellMap_GloballyRanked_mem_preferenceList
attribute [local simp] TunnellMap.GloballyRanked.finalPartner_mem_proposalTargets
attribute [local simp] TunnellMap.GloballyRanked.insertEquiv_at_left
attribute [local simp] TunnellMap.GloballyRanked.insertEquiv_symm_at_right
attribute [local simp] TunnellMap.GloballyRanked.length_preferenceList
attribute [local simp] TunnellMap.GloballyRanked.mem_preferenceList



set_option autoImplicit true
open TunnellMap
open TunnellMap.GloballyRanked
variable {K S T : Type*} [LinearOrder K] [Fintype S] [Fintype T]
  [DecidableEq S] [DecidableEq T]
open TunnellMap.GloballyRanked.DAState
variable (I : GloballyRanked K S T)
namespace TunnellMap.GloballyRanked.DAState
theorem _root_.solution (sourceOrder : List S)
    (hnodup : sourceOrder.Nodup) (hcomplete : ∀ s, s ∈ sourceOrder) :
    (initial I sourceOrder).Valid I := by
  refine ⟨hnodup, ?_, ?_, ?_⟩
  · intro s
    simpa [initial] using hcomplete s
  · intro s t
    simp [initial]
  · intro s t ht
    simp [initial] at ht
end TunnellMap.GloballyRanked.DAState
