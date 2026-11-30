-- Prove2me | Theorems.hex_39.hex_f8.Thm_P2M_Formalism_MainNotions_Ext_delta_ne__c0600b96aa8f
-- name    : P2M_Formalism_MainNotions_Ext_delta_ne__c0600b96aa8f
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:00:24.676054+00:00
-- url     : https://prove2.me/theorems/39f8ecf4-0c12-59db-93f0-9d1d4b47f61e
-- title:
--   P2 M Formalism Main Notions Ext delta ne  c0600b96aa8f: P2 M Formalism Main Notions Ext delta ne  c0600b96aa8f
-- statement:
--   The P2 M Formalism Main Notions Ext delta ne  c0600b96aa8f construction uses the P2 M Formalism Main Notions Ext delta ne  c0600b96aa8f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/PhEvenOf.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/PhEvenOf.lean#L9-L11

import Definitions.hex_17.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_EndIntWOf
import Definitions.hex_cc.hex_57.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TransInvOf
import Definitions.hex_b7.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RetLat
import Definitions.hex_1e.hex_2e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_PhEvenOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric

theorem P2M_Formalism_MainNotions_Ext_delta_ne__c0600b96aa8f (HI : IdealLattice) (D : D7) (cc : Ideal (NumberField.RingOfIntegers D.host.K)) (hc : cc ≠ ⊥) (δ : ℂ)
    (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ) : δ ≠ 0 := by sorry

alias «Formalism».«MainNotions».«Ext».«delta_ne'» := P2M_Formalism_MainNotions_Ext_delta_ne__c0600b96aa8f
