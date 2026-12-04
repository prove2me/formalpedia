-- Prove2me | Theorems.hex_45.hex_21.Thm_GlobalTheory_ThK_Dbl_Frame_frame_gram
-- name    : GlobalTheory.ThK.Dbl.Frame.frame_gram
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:13:35.269375+00:00
-- url     : https://prove2.me/theorems/45211d79-77e0-5c58-bd2a-0de2eb22125d
-- title:
--   Frame: frame gram
-- statement:
--   The Frame construction uses the frame gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/FrameA.lean#L38-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/FrameA.lean#L38-L63

import Mathlib
import Definitions.hex_1a.hex_d6.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtArch
import Definitions.hex_ac.hex_39.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameA
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Frame
open scoped Matrix
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
variable {S β : Type} [CommRing S] [Fintype β] [DecidableEq β]

theorem GlobalTheory.ThK.Dbl.Frame.frame_gram (c : S →+* S) (hc : ∀ z, c (c z) = z) {ε a : S} (hε : ε * ε = 1) (ha : a + c a = 1) {J : Matrix β β S}
    (hJ : (J.map c)ᵀ = ε • J) (g T : GL β S) (hT : g.1ᵀ * J * g.1.map c * T.1.map c = 1) :
    (two g * wit a T).1ᵀ * dbl J * (two g * wit a T).1.map c = fromBlocks 0 1 (ε • 1) 0 := by sorry
