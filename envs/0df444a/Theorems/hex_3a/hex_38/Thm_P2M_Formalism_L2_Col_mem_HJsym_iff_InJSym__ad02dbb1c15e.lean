-- Prove2me | Theorems.hex_3a.hex_38.Thm_P2M_Formalism_L2_Col_mem_HJsym_iff_InJSym__ad02dbb1c15e
-- name    : P2M_Formalism_L2_Col_mem_HJsym_iff_InJSym__ad02dbb1c15e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:23.68394+00:00
-- url     : https://prove2.me/theorems/3a385b6c-f569-5293-a6a6-337fd0b6f3c9
-- title:
--   P2 M Formalism L2 Col mem HJsym iff In JSym  ad02dbb1c15e: P2 M Formalism L2 Col mem HJsym iff In JSym  ad02dbb1c15e
-- statement:
--   The P2 M Formalism L2 Col mem HJsym iff In JSym  ad02dbb1c15e construction uses the P2 M Formalism L2 Col mem HJsym iff In JSym  ad02dbb1c15e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L276-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L276-L280

import Definitions.hex_aa.hex_d1.Def_Formalism_LocalToGlobal_Columns_RecLevelSym
import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_81.hex_35.Def_Formalism_LocalToGlobal_HermitianForms_DefsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col

theorem P2M_Formalism_L2_Col_mem_HJsym_iff_InJSym__ad02dbb1c15e {κ : Type} [CommRing κ] {k' : Type} [Field k'] (e : κ ≃+* k') {n k rS t j r : ℕ} (hr : r = k + 2 * rS + 1)
    (ht : 0 < t) (hn : n ≤ r + j * t + 1) (h : r ≤ n) (M : GL (Fin n) κ) :
    M ∈ HJsym κ n k r t j rS h ↔ Formalism.L2.Forms.InJSym k rS t false ((M : Matrix (Fin n) (Fin n) κ).map e) := by sorry

alias «Formalism».«L2».«Col».«mem_HJsym_iff_InJSym'» := P2M_Formalism_L2_Col_mem_HJsym_iff_InJSym__ad02dbb1c15e
