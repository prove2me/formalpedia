-- Prove2me | Theorems.hex_46.hex_29.Thm_LateralTheory_CohomologicalPurity_Hz_inv_retr
-- name    : LateralTheory.CohomologicalPurity.Hz.inv_retr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:33:23.5143+00:00
-- url     : https://prove2.me/theorems/46297e9d-fa37-5104-8c2d-fa6207700732
-- title:
--   Hz: inv retr
-- statement:
--   The Hz construction uses the inv retr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafInvPf.lean#L9-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafInvPf.lean#L9-L13

import Definitions.hex_a0.hex_b7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCut
import Definitions.hex_9e.hex_42.Def_Development_EtaleCohomology_CohomologicalPurity_LeafInvPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
variable {A : Type} [CommRing A]

theorem LateralTheory.CohomologicalPurity.Hz.inv_retr (I : Ideal A) (x : A) (hx : Ideal.Quotient.mk I x = 1) :
    ∃ r : Localization.Away x →+* A ⧸ I, r.comp (algebraMap A (Localization.Away x)) = Ideal.Quotient.mk I := by sorry
