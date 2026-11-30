-- Prove2me | Theorems.hex_0e.hex_bd.Thm_LateralTheory_E_H2CurveOrder_KummerH0Surjection_kumSC_g_kumM
-- name    : LateralTheory.E.H2CurveOrder.KummerH0Surjection.kumSC_g_kumM
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:35:44.62498+00:00
-- url     : https://prove2.me/theorems/0ebd59b8-5e1d-5b03-9913-0aa7ed57fac3
-- title:
--   Kummer H0 Surjection: kum SC g kum M
-- statement:
--   The Kummer H0 Surjection construction uses the kum SC g kum M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/KummerH0Surjection.lean#L108-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/KummerH0Surjection.lean#L108-L108

import Definitions.hex_16.hex_5d.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumSeqPf
import Definitions.hex_19.hex_f0.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_KummerH0Surjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumSeqPf
open CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.KummerH0Surjection

theorem LateralTheory.E.H2CurveOrder.KummerH0Surjection.kumSC_g_kumM (q : ℕ) : (kumSC q).g ≫ kumM q = powGm q := by sorry
