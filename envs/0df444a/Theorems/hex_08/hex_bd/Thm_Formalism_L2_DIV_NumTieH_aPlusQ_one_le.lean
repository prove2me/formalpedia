-- Prove2me | Theorems.hex_08.hex_bd.Thm_Formalism_L2_DIV_NumTieH_aPlusQ_one_le
-- name    : Formalism.L2.DIV.NumTieH.aPlusQ_one_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T14:14:29.120401+00:00
-- url     : https://prove2.me/theorems/08bd2c09-72da-5ae5-ae52-91ef24372702
-- title:
--   Num Tie H: a Plus Q one le
-- statement:
--   The Num Tie H construction uses the a Plus Q one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeNum.lean#L108-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeNum.lean#L108-L111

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

theorem Formalism.L2.DIV.NumTieH.aPlusQ_one_le {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ D.R.m) (τ : D.what₂.Tau) {i : ℕ} (hi : i < (D.R.sigW j).1) :
    1 ≤ DV.aPlusQ D j τ i := by sorry
