-- Prove2me | Theorems.hex_30.hex_4b.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPowPf_powCof_map
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuSurjPowPf.powCof_map
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T21:55:11.600449+00:00
-- url     : https://prove2.me/theorems/304bc693-c50b-5f0d-ad6b-662310aa12ff
-- title:
--   Leaf Kum Mu Surj Pow Pf: pow Cof map
-- statement:
--   The Leaf Kum Mu Surj Pow Pf construction uses the pow Cof map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPowPf.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPowPf.lean#L13-L15

import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
import Definitions.hex_83.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPowPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuSurjPowPf

theorem LateralTheory.E.H2CurveOrder.LeafKumMuSurjPowPf.powCof_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (u v : A) (q : ℕ) :
    φ (powCof u v q) = powCof (φ u) (φ v) q := by sorry
