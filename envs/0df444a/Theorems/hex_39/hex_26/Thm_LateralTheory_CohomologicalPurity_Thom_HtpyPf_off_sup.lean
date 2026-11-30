-- Prove2me | Theorems.hex_39.hex_26.Thm_LateralTheory_CohomologicalPurity_Thom_HtpyPf_off_sup
-- name    : LateralTheory.CohomologicalPurity.Thom.HtpyPf.off_sup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:38:06.342209+00:00
-- url     : https://prove2.me/theorems/39269ff6-28d2-5bb6-b513-ff6739915a56
-- title:
--   Htpy Pf: off sup
-- statement:
--   The Htpy Pf construction uses the off sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyPf.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHtpyPf.lean#L39-L43

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_a2.hex_8a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.HtpyPf

theorem LateralTheory.CohomologicalPurity.Thom.HtpyPf.off_sup (A : Type) [CommRing A] (I J : Ideal A) : off A (I ⊔ J) = off A I ⊔ off A J := by sorry
