-- Prove2me | Theorems.hex_45.hex_90.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPrimPf_cycPair_X
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuSurjPrimPf.cycPair_X
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:56:14.430156+00:00
-- url     : https://prove2.me/theorems/45907570-916d-5299-b6f2-2842812b2b88
-- title:
--   Leaf Kum Mu Surj Prim Pf: cyc Pair X
-- statement:
--   The Leaf Kum Mu Surj Prim Pf construction uses the cyc Pair X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPrimPf.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPrimPf.lean#L29-L33

import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
import Definitions.hex_57.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPrimPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuSurjPrimPf

theorem LateralTheory.E.H2CurveOrder.LeafKumMuSurjPrimPf.cycPair_X (q : ℕ) (B : Type) [CommRing B] (hq : IsUnit (q : B)) :
    aeval (cycPair q B hq).X (cyclotomic q ℤ) = 0 := by sorry
