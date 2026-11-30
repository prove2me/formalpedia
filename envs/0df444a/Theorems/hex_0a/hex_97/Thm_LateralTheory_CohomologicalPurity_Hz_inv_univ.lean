-- Prove2me | Theorems.hex_0a.hex_97.Thm_LateralTheory_CohomologicalPurity_Hz_inv_univ
-- name    : LateralTheory.CohomologicalPurity.Hz.inv_univ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:33:35.323185+00:00
-- url     : https://prove2.me/theorems/0a97fb7e-ec7f-47be-8139-b20eb3988485
-- title:
--   Hz: inv univ
-- statement:
--   The Hz construction uses the inv univ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafInvPf.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafInvPf.lean#L32-L43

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

theorem LateralTheory.CohomologicalPurity.Hz.inv_univ (I : Ideal A) (i : A) (hi : i ∈ I) : Univ (algebraMap A (Localization.Away (1 + i))) I := by sorry
