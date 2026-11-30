-- Prove2me | Theorems.hex_1a.hex_e7.Thm_LateralTheory_E_ZModFlatnessFromBaerCriterion_flatS_of_sec
-- name    : LateralTheory.E.ZModFlatnessFromBaerCriterion.flatS_of_sec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:44:43.801878+00:00
-- url     : https://prove2.me/theorems/1ae73d75-b148-573b-a2f1-75d3a3a57e99
-- title:
--   ZMod Flatness From Baer Criterion: flat S of sec
-- statement:
--   The ZMod Flatness From Baer Criterion construction uses the flat S of sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwistTensorRestriction.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwistTensorRestriction.lean#L19-L25

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_fc.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_TwistTensorRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ZModFlatnessFromBaerCriterion

theorem LateralTheory.E.ZModFlatnessFromBaerCriterion.flatS_of_sec {R : Type} [CommRing R] (M : Shv R)
    (h : ∀ U : Scheme.{0}, Module.Flat (ULift.{1} R) (Sec M U)) : FlatS M := by sorry
