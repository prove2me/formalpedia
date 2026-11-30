-- Prove2me | Theorems.hex_08.hex_28.Thm_LateralTheory_E_ProjGPf_isUnit_f_fg
-- name    : LateralTheory.E.ProjGPf.isUnit_f_fg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:29:34.421293+00:00
-- url     : https://prove2.me/theorems/08280750-401a-5ff3-8c71-909ec69ed3a0
-- title:
--   Proj GPf: is Unit f fg
-- statement:
--   The Proj GPf construction uses the is Unit f fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjGPf.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ProjGPf.lean#L10-L11

import Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf
import Definitions.hex_d2.hex_3a.Def_Development_EtaleCohomology_EtaleSheaves_ProjGPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf LateralTheory.E.TorEtPf
open LateralTheory LateralTheory.E LateralTheory.E.ProjGPf
variable {S : Type} [CommRing S]

theorem LateralTheory.E.ProjGPf.isUnit_f_fg (f g : S) : IsUnit (algebraMap S (Localization.Away (f * g)) f) := by sorry
