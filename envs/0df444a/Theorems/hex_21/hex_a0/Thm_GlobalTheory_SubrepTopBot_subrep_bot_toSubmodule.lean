-- Prove2me | Theorems.hex_21.hex_a0.Thm_GlobalTheory_SubrepTopBot_subrep_bot_toSubmodule
-- name    : GlobalTheory.SubrepTopBot.subrep_bot_toSubmodule
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T08:35:47.493075+00:00
-- url     : https://prove2.me/theorems/21a0196f-be92-47d4-971b-5e1ba063ef75
-- title:
--   Subrep Top Bot: subrep bot to Submodule
-- statement:
--   The Subrep Top Bot construction uses the subrep bot to Submodule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SubrepTopToSubmodule.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SubrepTopToSubmodule.lean#L7-L8

import Mathlib
import Definitions.hex_f5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubrepTopToSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SubrepTopBot
open Representation

theorem GlobalTheory.SubrepTopBot.subrep_bot_toSubmodule {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : (⊥ : Subrepresentation ρ).toSubmodule = ⊥ := by sorry
