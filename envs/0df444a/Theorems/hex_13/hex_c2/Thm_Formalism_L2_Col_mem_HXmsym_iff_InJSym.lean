-- Prove2me | Theorems.hex_13.hex_c2.Thm_Formalism_L2_Col_mem_HXmsym_iff_InJSym
-- name    : Formalism.L2.Col.mem_HXmsym_iff_InJSym
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:56:46.19409+00:00
-- url     : https://prove2.me/theorems/13c21730-ce53-54c4-9d05-61efa8fed8c8
-- title:
--   Col: mem HXmsym iff In JSym
-- statement:
--   The Col construction uses the mem HXmsym iff In JSym property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L115-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelSymF.lean#L115-L159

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
variable {κ : Type} [CommRing κ] {k' : Type} [Field k']

theorem Formalism.L2.Col.mem_HXmsym_iff_InJSym (e : κ ≃+* k') {n k rS t m : ℕ} (ht : 0 < t) (hn : n = k + 2 * rS + 1 + m * t + 1)
    (h : k + 2 * rS + 1 ≤ n) (M : GL (Fin n) κ) :
    M ∈ HXmsym κ n k (k + 2 * rS + 1) t m rS h ↔
      Formalism.L2.Forms.InJSym k rS t true ((M : Matrix (Fin n) (Fin n) κ).map e) := by sorry
