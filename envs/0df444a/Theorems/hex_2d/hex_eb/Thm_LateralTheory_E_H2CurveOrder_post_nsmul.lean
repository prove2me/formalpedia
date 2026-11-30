-- Prove2me | Theorems.hex_2d.hex_eb.Thm_LateralTheory_E_H2CurveOrder_post_nsmul
-- name    : LateralTheory.E.H2CurveOrder.post_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:59:35.390292+00:00
-- url     : https://prove2.me/theorems/2deb1ca1-a044-5cd1-8efa-2d0fb1de0137
-- title:
--   H2 Curve Order: post nsmul
-- statement:
--   The H2 Curve Order construction uses the post nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/ResMapNsmulHomotopy.lean#L45-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/ResMapNsmulHomotopy.lean#L45-L57

import Definitions.hex_0d.hex_aa.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumDeltaPf
import Definitions.hex_dc.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuMapPf
import Definitions.hex_da.hex_a7.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPfGlue
import Definitions.hex_2e.hex_11.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_TwLocGenPf
import Definitions.hex_66.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_GmSepPf
import Definitions.hex_83.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPowPf
import Definitions.hex_57.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPrimPf
import Definitions.hex_32.hex_8b.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafUnitRootPf
import Definitions.hex_b3.hex_43.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_ResMapNsmulHomotopy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder
open LateralTheory.E.E4 LeafKumSeqPf KummerH0Surjection

theorem LateralTheory.E.H2CurveOrder.post_nsmul (K : Cx ℤ) (F : Shv ℤ) (q : ℕ) (n : ℤ) (x : HK ℤ K F n) :
    HK.post ℤ K (q • 𝟙 F) n x = q • x := by sorry
