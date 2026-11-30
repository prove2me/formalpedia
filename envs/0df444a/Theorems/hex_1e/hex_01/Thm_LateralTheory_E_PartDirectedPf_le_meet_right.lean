-- Prove2me | Theorems.hex_1e.hex_01.Thm_LateralTheory_E_PartDirectedPf_le_meet_right
-- name    : LateralTheory.E.PartDirectedPf.le_meet_right
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:01:13.685399+00:00
-- url     : https://prove2.me/theorems/1e013622-742a-56ba-b737-ab13a6fb4fe8
-- title:
--   Part Directed Pf: le meet right
-- statement:
--   The Part Directed Pf construction uses the le meet right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartDirectedPf.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartDirectedPf.lean#L60-L66

import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Definitions.hex_90.hex_e1.Def_Development_EtaleCohomology_EtaleSheaves_PartDirectedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.PartDirectedPf
local notation "PT" => LateralTheory.E.PartDiagCut.Part
variable {A : Type} [CommRing A]

theorem LateralTheory.E.PartDirectedPf.le_meet_right (P Q : PT A) : Q ≤ meet P Q := by sorry
