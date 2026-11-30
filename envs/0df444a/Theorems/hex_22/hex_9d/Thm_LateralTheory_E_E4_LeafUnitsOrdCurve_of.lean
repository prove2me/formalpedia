-- Prove2me | Theorems.hex_22.hex_9d.Thm_LateralTheory_E_E4_LeafUnitsOrdCurve_of
-- name    : LateralTheory.E.E4.LeafUnitsOrdCurve_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:35:42.020682+00:00
-- url     : https://prove2.me/theorems/229dc490-10cc-5652-b48b-500fafb87992
-- title:
--   E4: Leaf Units Ord Curve of
-- statement:
--   The E4 construction uses the Leaf Units Ord Curve of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfB.lean#L72-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafUnitsPfB.lean#L72-L75

import Definitions.hex_4a.hex_a8.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfA
import Definitions.hex_ac.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafUnitsPfB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.E4

theorem LateralTheory.E.E4.LeafUnitsOrdCurve_of (hN : LeafNoetherCurve) (hV : LeafOrdAtInfinity) : LeafUnitsOrdCurve := by sorry
