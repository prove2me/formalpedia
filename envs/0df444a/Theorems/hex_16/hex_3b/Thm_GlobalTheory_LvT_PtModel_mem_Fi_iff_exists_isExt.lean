-- Prove2me | Theorems.hex_16.hex_3b.Thm_GlobalTheory_LvT_PtModel_mem_Fi_iff_exists_isExt
-- name    : GlobalTheory.LvT.PtModel.mem_Fi_iff_exists_isExt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:42:20.922379+00:00
-- url     : https://prove2.me/theorems/163bd094-f6a2-5c60-a8ea-147429d9dd47
-- title:
--   Pt Model: mem Fi iff exists is Ext
-- statement:
--   The Pt Model construction uses the mem Fi iff exists is Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemFormsIffExistsEquivariantExtension.lean#L9-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MemFormsIffExistsEquivariantExtension.lean#L9-L35

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_54.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemFormsIffExistsEquivariantExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Classical NumberField GlobalTheory.LvT
open Formalism.MainNotions.product_first_zeroth_parts (Ow tops wsum ten blk nfAll CSpan IntSpan Nm_succ wSh cTw)
open GlobalTheory GlobalTheory.LvT

theorem GlobalTheory.LvT.PtModel.mem_Fi_iff_exists_isExt : ∀ (D : D7) (u : D.what₂.Word) (X : Ch D u) (i : ℕ) (M : PtModel X i)
    (φ : Fn X i), φ ∈ X.fm.Fi i ↔ ∃ Φ, M.IsExt φ Φ := by sorry
