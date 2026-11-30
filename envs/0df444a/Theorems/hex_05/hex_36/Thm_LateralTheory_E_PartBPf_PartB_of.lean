-- Prove2me | Theorems.hex_05.hex_36.Thm_LateralTheory_E_PartBPf_PartB_of
-- name    : LateralTheory.E.PartBPf.PartB_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:00:20.475639+00:00
-- url     : https://prove2.me/theorems/05363a78-5ebb-55ef-b5c3-4606abe17610
-- title:
--   Part BPf: Part B of
-- statement:
--   The Part BPf construction uses the Part B of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartBPf.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PartBPf.lean#L35-L39

import Definitions.hex_42.hex_58.Def_Development_EtaleCohomology_EtaleSheaves_PartDiagCut
import Definitions.hex_a2.hex_35.Def_Development_EtaleCohomology_EtaleSheaves_PartBPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.PartDiagCut
open LateralTheory LateralTheory.E LateralTheory.E.PartBPf

theorem LateralTheory.E.PartBPf.PartB_of : LateralTheory.E.PartDiagCut.PartB := by sorry
