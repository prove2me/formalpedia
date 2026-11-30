-- Prove2me | Theorems.hex_16.hex_82.Thm_LateralTheory_E_H2CurveOrder_LeafKumSecSurjPf_kum_le
-- name    : LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf.kum_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:40:56.628819+00:00
-- url     : https://prove2.me/theorems/1682d6aa-cd3f-5f9e-8500-6cf14918fefd
-- title:
--   Leaf Kum Sec Surj Pf: kum le
-- statement:
--   The Leaf Kum Sec Surj Pf construction uses the kum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumSecSurjPf.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumSecSurjPf.lean#L43-L48

import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
import Definitions.hex_97.hex_f4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSecSurjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf LateralTheory.E.H2CurveOrder.KummerH0Surjection
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf

theorem LateralTheory.E.H2CurveOrder.LeafKumSecSurjPf.kum_le (q : ℕ) {U : Scheme.{0}} (s : Sec Gm U) :
    Presheaf.imageSieve (powGm q).hom s ≤ Presheaf.imageSieve (kumM q).hom s := by sorry
