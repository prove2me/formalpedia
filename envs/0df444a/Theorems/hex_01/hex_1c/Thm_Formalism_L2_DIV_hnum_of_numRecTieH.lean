-- Prove2me | Theorems.hex_01.hex_1c.Thm_Formalism_L2_DIV_hnum_of_numRecTieH
-- name    : Formalism.L2.DIV.hnum_of_numRecTieH
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T14:14:17.458769+00:00
-- url     : https://prove2.me/theorems/011c28ac-7d6f-56c8-9c31-92cb536b84f8
-- title:
--   DIV: hnum of num Rec Tie H
-- statement:
--   The DIV construction uses the hnum of num Rec Tie H property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeNum.lean#L220-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/RecBridgeNum.lean#L220-L239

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
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions

theorem Formalism.L2.DIV.hnum_of_numRecTieH (Nd : NumDatum) {J : Type} [Fintype J] (eJ : J ≃ Fin Nd.R.m) (δ : Code Nd) (Tl : ℕ)
    (Nc lam0 C0 ce Ch Sw C1 : ℝ) (H : Nd.NumFacts δ Nc lam0 C0 ce Ch Sw C1) {D : D7} (L : SizeData₂ D) (u : D.what₂.Word)
    (Del h0 : ℕ) (t : NumRecTieH Nd L u δ Tl Del h0) :
    (RecNums.ofNum Nd eJ δ Tl Nc lam0 C0 ce Ch Sw C1 H).hu =
      DV.SZbP D L Ch u + (∑ j ∈ SizeData₂.lifts D, DV.kernelPlaceMeanBound D L Ch u j) - ∑ j ∈ SizeData₂.lifts D, DV.L6lo D L Ch j := by sorry
