-- Prove2me | solution 1 for Formalism.MainNotions.DIV.HookProducts.RBCompl3.wSz_eq_wj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:20:11.673545+00:00
-- url     : https://prove2.me/submissions/def7b754-c38e-401c-9434-6279c5ff6651

import Definitions.hex_17.hex_4d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AbsPhFSubLeOfLe
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_eb.hex_e3.Def_Formalism_SharpRestriction_Divisibility_HookProducts_Compl3Record

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.RBCompl3
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV.HookProducts.RBCompl3
theorem _root_.solution (D : D7) (i : ℕ) (hi : i < D.R.m) (τ : D.what₂.Tau) : DV.wSz D (i + 1) τ = wj D (i + 1) τ := by
  unfold DV.wSz wj
  rw [dif_pos ⟨by omega, by omega⟩, dif_pos (by omega)]
end Formalism.MainNotions.DIV.HookProducts.RBCompl3
