-- Prove2me | Theorems.hex_41.hex_a4.Thm_Formalism_L2_DIV_NumTieH_aPlusQ_anti
-- name    : Formalism.L2.DIV.NumTieH.aPlusQ_anti
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T14:14:41.997344+00:00
-- url     : https://prove2.me/theorems/41a47f6e-69cb-55e2-9cfd-b234a04b7aa6
-- title:
--   Num Tie H: a Plus Q anti
-- statement:
--   The Num Tie H construction uses the a Plus Q anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeNum.lean#L102-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeNum.lean#L102-L106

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

theorem Formalism.L2.DIV.NumTieH.aPlusQ_anti {j : ℕ} (hj : j ≤ D.R.m) (τ : D.what₂.Tau) {i l : ℕ} (hil : i ≤ l) (hl : l < (D.R.sigW j).1) :
    DV.aPlusQ D j τ l ≤ DV.aPlusQ D j τ i := by sorry
