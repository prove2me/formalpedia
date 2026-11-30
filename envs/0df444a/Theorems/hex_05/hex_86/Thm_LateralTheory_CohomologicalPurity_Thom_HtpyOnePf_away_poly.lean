-- Prove2me | Theorems.hex_05.hex_86.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyOnePf_away_poly
-- name    : LateralTheory.CohomologicalPurity.Thom.HtpyOnePf.away_poly
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:09.10485+00:00
-- url     : https://prove2.me/theorems/05868a75-03aa-5807-92c1-35e9bb89ea4e
-- title:
--   Htpy One Pf: away poly
-- statement:
--   The Htpy One Pf construction uses the away poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyOnePf.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyOnePf.lean#L36-L40

import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
import Definitions.hex_3d.hex_aa.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyOnePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.HtpyOnePf
attribute [local instance] Polynomial.algebra

theorem LateralTheory.CohomologicalPurity.Thom.HtpyOnePf.away_poly (A : Type) [CommRing A] (x : A) :
    IsLocalization.Away (C x) (Polynomial (Localization.Away x)) := by sorry
