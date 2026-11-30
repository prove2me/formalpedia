-- Prove2me | Theorems.hex_3d.hex_ee.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPrimPf_prim_of_hom
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuSurjPrimPf.prim_of_hom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:56:15.581168+00:00
-- url     : https://prove2.me/theorems/3dee4ae8-6633-5e88-a421-928dcba95ace
-- title:
--   Leaf Kum Mu Surj Prim Pf: prim of hom
-- statement:
--   The Leaf Kum Mu Surj Prim Pf construction uses the prim of hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPrimPf.lean#L87-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPrimPf.lean#L87-L92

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

theorem LateralTheory.E.H2CurveOrder.LeafKumMuSurjPrimPf.prim_of_hom (q : ℕ) (B : Type) [CommRing B] (hq : IsUnit (q : B)) {A : Type} [CommRing A]
    (ψ : (cycPair q B hq).Ring →+* A) : Nonempty (Prim q A) := by sorry
