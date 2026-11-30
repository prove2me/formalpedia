-- Prove2me | Theorems.hex_18.hex_2b.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_isSheaf_types
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.isSheaf_types
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:31:23.485524+00:00
-- url     : https://prove2.me/theorems/182b4bec-ec18-56a1-8591-ea06c62f85cb
-- title:
--   Leaf Kum Mu Surj Pf: is Sheaf types
-- statement:
--   The Leaf Kum Mu Surj Pf construction uses the is Sheaf types property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPf.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPf.lean#L26-L29

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf

theorem LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.isSheaf_types {R : Type} [CommRing R] (F : Shv R) :
    Presieve.IsSheaf Scheme.etaleTopology (F.obj ⋙ forget _) := by sorry
