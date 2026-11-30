-- Prove2me | Theorems.hex_28.hex_14.Thm_LateralTheory_E_LeafNewtonPf_nser_eq
-- name    : LateralTheory.E.LeafNewtonPf.nser_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:46:39.875+00:00
-- url     : https://prove2.me/theorems/28148a57-5aa0-5a3e-8422-a9ec41b3ad30
-- title:
--   Leaf Newton Pf: nser eq
-- statement:
--   The Leaf Newton Pf construction uses the nser eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNewtonPf.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNewtonPf.lean#L15-L16

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_9d.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafNewtonPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open LateralTheory LateralTheory.E LateralTheory.E.LeafNewtonPf

theorem LateralTheory.E.LeafNewtonPf.nser_eq {A : Type 1} [CommRing A] (c : ℕ → A) {s : PowerSeries A} (h0 : constantCoeff (mk c) = 1)
    (h : s * mk c = -(X * derivative A (mk c))) : nser c = s := by sorry
