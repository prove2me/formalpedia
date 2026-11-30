-- Prove2me | solution 1 for Replay.minReplaySet_compatible_with_log
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T21:19:53.997802+00:00
-- url     : https://prove2.me/submissions/69cf8992-42cd-4cb1-a4a5-64a1f3eaaa55

import Definitions.hex_79.hex_81.Def_EventStructures_Prime_Configuration
import Definitions.hex_8d.hex_99.Def_EventStructures_Prime_Log
import Definitions.hex_18.hex_68.Def_EventStructures_Family_Replay
import Definitions.hex_08.hex_a8.Def_EventStructures_Stable_Replay
import Definitions.hex_a6.hex_a4.Def_EventStructures_Prime_Replay
import Theorems.hex_53.hex_22.Thm_Replay_downset_compatible_with_log
import Theorems.hex_7c.hex_09.Thm_GES_toFamily_Config
import Theorems.hex_df.hex_a2.Thm_GES_toFamily_Event
import Theorems.hex_53.hex_e0.Thm_PES_enables_iff
import Theorems.hex_df.hex_02.Thm_PES_toFamily_Config
import Theorems.hex_3c.hex_fd.Thm_PES_toFamily_Event
import Theorems.hex_3e.hex_fd.Thm_SES_toFamily_Config
attribute [local simp] GES.toFamily_Config
attribute [local simp] GES.toFamily_Event
attribute [local simp] PES.enables_iff
attribute [local simp] PES.toFamily_Config
attribute [local simp] PES.toFamily_Event
attribute [local simp] SES.toFamily_Config



set_option autoImplicit true
variable {L : Type*} (es : PES L)
open PES
open Configuration
open Log
local infixl:50 " ⊨ " => PES.compatibleWithLog es
open Replay
local infixl:50 " ## " => es.minimalConflict
local infixl:50 " # " => es.conflict
namespace Replay
theorem _root_.solution {l : Set es.Event}
    (hl_conflict_free : ∀ {e₁ e₂}, e₁ ∈ l → e₂ ∈ l → ¬(e₁ # e₂)) :
    ∀ x ∈ minReplaySet es l, ∀ e ∈ l, ¬(x # e) := by
  intro x hx e he
  simp only [minReplaySet, downset, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hx
  obtain ⟨e', he', hxe'⟩ := hx
  exact downset_compatible_with_log es he' hxe' hl_conflict_free e he
end Replay
