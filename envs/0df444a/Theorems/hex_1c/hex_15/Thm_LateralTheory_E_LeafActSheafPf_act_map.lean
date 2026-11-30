-- Prove2me | Theorems.hex_1c.hex_15.Thm_LateralTheory_E_LeafActSheafPf_act_map
-- name    : LateralTheory.E.LeafActSheafPf.act_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:08:49.162075+00:00
-- url     : https://prove2.me/theorems/1c153c18-2233-52c1-8593-9f70fd35cb3c
-- title:
--   Leaf Act Sheaf Pf: act map
-- statement:
--   The Leaf Act Sheaf Pf construction uses the act map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafActSheafPf.lean#L171-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafActSheafPf.lean#L171-L174

import Definitions.hex_68.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitActPfAug
import Definitions.hex_5c.hex_92.Def_Development_EtaleCohomology_EtaleSheaves_LeafActSheafPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafActSheafPf
open LateralTheory.E.CupProductRingLaws LateralTheory.E.LeafUnitActPfAug LateralTheory.E.LeafUnitPairPf LateralTheory.E.LeafUnitActPf
variable {q : ℕ}

theorem LateralTheory.E.LeafActSheafPf.act_map {F G : Shv (ZMod q)} (φ : F ⟶ G) {U : Scheme.{0}} (a : Sec (tw q 0) U) (b : Sec F U) :
    Sec.map φ (act F a b) = act G a (Sec.map φ b) := by sorry
