-- Prove2me | Theorems.hex_3b.hex_fb.Thm_Formalism_L2_DIV_NumTieH_apN_anti
-- name    : Formalism.L2.DIV.NumTieH.apN_anti
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T14:14:53.692831+00:00
-- url     : https://prove2.me/theorems/3bfb2322-b9ea-5f6e-ad9c-d8812fb3677b
-- title:
--   Num Tie H: ap N anti
-- statement:
--   The Num Tie H construction uses the ap N anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeNum.lean#L133-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeNum.lean#L133-L140

import Definitions.hex_7a.hex_1c.Def_Formalism_LocalToGlobal_Divisibility_RecBridge
import Definitions.hex_5f.hex_7c.Def_Formalism_SharpRestriction_Divisibility_HookProducts_HookProd
import Definitions.hex_d6.hex_bf.Def_Formalism_LocalToGlobal_Divisibility_RecBridgeNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.NumTieH
open Formalism.BasicNotions Formalism.L2.DIV Formalism.MainNotions.G
variable (D : D7) (L : SizeData₂ D) (Del h0 : ℕ)

theorem Formalism.L2.DIV.NumTieH.apN_anti {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ D.R.m) (z : Bool × HH D) {i l : ℕ} (hil : i < l) (hl : l < (D.R.sigW j).1) :
    (ofRecord D L Del h0).apN j z l ≤ (ofRecord D L Del h0).apN j z i := by sorry
