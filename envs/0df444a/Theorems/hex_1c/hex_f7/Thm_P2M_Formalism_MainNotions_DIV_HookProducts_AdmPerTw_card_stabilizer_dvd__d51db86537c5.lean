-- Prove2me | Theorems.hex_1c.hex_f7.Thm_P2M_Formalism_MainNotions_DIV_HookProducts_AdmPerTw_card_stabilizer_dvd__d51db86537c5
-- name    : P2M_Formalism_MainNotions_DIV_HookProducts_AdmPerTw_card_stabilizer_dvd__d51db86537c5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T14:49:19.006175+00:00
-- url     : https://prove2.me/theorems/1cf7e1b9-363c-567f-8108-2f0714921235
-- title:
--   P2 M Formalism Main Notions DIV Hook Products Adm Per Tw card stabilizer dvd  d51db86537c5: P2 M Formalism Main Notions DIV Hook Products Adm Per Tw card stabilizer dvd  d51db86537c5
-- statement:
--   The P2 M Formalism Main Notions DIV Hook Products Adm Per Tw card stabilizer dvd  d51db86537c5 construction uses the P2 M Formalism Main Notions DIV Hook Products Adm Per Tw card stabilizer dvd  d51db86537c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AdmPerTw.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/AdmPerTw.lean#L42-L47

import Mathlib
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_fc.hex_69.Def_Formalism_SharpRestriction_Divisibility_StatementFT_PeriodPointConditions
import Definitions.hex_92.hex_96.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AdmPerTw
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.AdmPerTw
variable {D : D7}

theorem P2M_Formalism_MainNotions_DIV_HookProducts_AdmPerTw_card_stabilizer_dvd__d51db86537c5 (hD : DGamDef D) (T : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (c : (T.fm u μ).clsP) :
    Nat.card ((T.fm u μ).stabilizer₂ c) ∣ (D.mem u).C.DGam := by sorry

alias «Formalism».«MainNotions».«DIV».«HookProducts».«AdmPerTw».«card_stabilizer_dvd₂» := P2M_Formalism_MainNotions_DIV_HookProducts_AdmPerTw_card_stabilizer_dvd__d51db86537c5
