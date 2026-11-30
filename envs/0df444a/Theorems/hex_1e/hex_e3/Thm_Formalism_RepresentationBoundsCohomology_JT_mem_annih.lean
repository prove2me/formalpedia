-- Prove2me | Theorems.hex_1e.hex_e3.Thm_Formalism_RepresentationBoundsCohomology_JT_mem_annih
-- name    : Formalism.RepresentationBoundsCohomology.JT.mem_annih
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:53:01.461839+00:00
-- url     : https://prove2.me/theorems/1ee3aae7-9207-5bf4-b61a-ce9fb6c55bc4
-- title:
--   JT: mem annih
-- statement:
--   The JT construction uses the mem annih property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CharacterSplitJumps/CharacterJumpProofs/MemAnnih.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/CharacterSplitJumps/CharacterJumpProofs/MemAnnih.lean#L14-L17

import Definitions.hex_03.hex_df.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_Statement
import Definitions.hex_ac.hex_36.Def_Formalism_WachLatticeTwists_CharacterSplitJumps_CharacterJumpProofs_MemAnnih
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JT
open Formalism.NG

theorem Formalism.RepresentationBoundsCohomology.JT.mem_annih {O Cw Cs P : Type*} [CommRing O] [AddCommGroup Cw] [Module O Cw]
    [AddCommGroup Cs] [Module O Cs] [AddCommGroup P] [Module O P] (pr : Cw →ₗ[O] Cs →ₗ[O] P)
    (U : Submodule O Cs) (x : Cw) : x ∈ annih pr U ↔ ∀ t ∈ U, pr x t = 0 := by sorry
