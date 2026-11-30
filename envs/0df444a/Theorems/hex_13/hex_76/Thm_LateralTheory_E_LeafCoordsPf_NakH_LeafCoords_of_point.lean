-- Prove2me | Theorems.hex_13.hex_76.Thm_LateralTheory_E_LeafCoordsPf_NakH_LeafCoords_of_point
-- name    : LateralTheory.E.LeafCoordsPf.NakH.LeafCoords_of_point
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:54:47.845736+00:00
-- url     : https://prove2.me/theorems/1376a670-9edf-56a7-991e-a9305d9d0fe3
-- title:
--   Nak H: Leaf Coords of point
-- statement:
--   The Nak H construction uses the Leaf Coords of point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPfNakH.lean#L63-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPfNakH.lean#L63-L64

import Definitions.hex_a0.hex_bf.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPf
import Definitions.hex_ee.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPfNakH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPf.NakH
open scoped Pointwise
open Polynomial

theorem LateralTheory.E.LeafCoordsPf.NakH.LeafCoords_of_point (hPt : LeafCoordsPoint) : LateralTheory.E.LeafChartRingPf.LeafCoords := by sorry
