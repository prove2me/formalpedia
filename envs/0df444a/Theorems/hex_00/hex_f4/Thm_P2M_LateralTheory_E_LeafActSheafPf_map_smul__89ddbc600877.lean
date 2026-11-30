-- Prove2me | Theorems.hex_00.hex_f4.Thm_P2M_LateralTheory_E_LeafActSheafPf_map_smul__89ddbc600877
-- name    : P2M_LateralTheory_E_LeafActSheafPf_map_smul__89ddbc600877
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:08:49.114879+00:00
-- url     : https://prove2.me/theorems/00f44f4d-fbb7-5197-9867-30ca7c36def5
-- title:
--   P2 M Lateral Theory E Leaf Act Sheaf Pf map smul  89ddbc600877: P2 M Lateral Theory E Leaf Act Sheaf Pf map smul  89ddbc600877
-- statement:
--   The P2 M Lateral Theory E Leaf Act Sheaf Pf map smul  89ddbc600877 construction uses the P2 M Lateral Theory E Leaf Act Sheaf Pf map smul  89ddbc600877 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafActSheafPf.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafActSheafPf.lean#L30-L31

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
variable {R : Type} [CommRing R]

theorem P2M_LateralTheory_E_LeafActSheafPf_map_smul__89ddbc600877 {F G : Shv R} (φ : F ⟶ G) {U : Scheme.{0}} (c : ULift.{1} R) (y : Sec F U) :
    Sec.map φ (c • y) = c • Sec.map φ y := by sorry

alias «LateralTheory».«E».«LeafActSheafPf».«map_smul'» := P2M_LateralTheory_E_LeafActSheafPf_map_smul__89ddbc600877
