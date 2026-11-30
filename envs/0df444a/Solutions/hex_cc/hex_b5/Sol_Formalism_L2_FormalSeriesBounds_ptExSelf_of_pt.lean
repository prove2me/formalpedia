-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ptExSelf_of_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:40:52.627954+00:00
-- url     : https://prove2.me/submissions/b1a32561-17e8-41e4-ab1a-591b44409ef9

import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAddCvSelf
import Definitions.hex_a9.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (h : PTSelfSt) : PTExSelfSt := by
  intro C _ _ V O _ _ dd Y d _ I0 _ p g a w hw hty
  obtain ⟨x, hx, h0, -⟩ := h C V O dd Y d I0 p g a w hw hty
  exact ⟨x, hx, fun c => congrFun h0 (Sum.inl c)⟩
end Formalism.L2.FormalSeriesBounds
