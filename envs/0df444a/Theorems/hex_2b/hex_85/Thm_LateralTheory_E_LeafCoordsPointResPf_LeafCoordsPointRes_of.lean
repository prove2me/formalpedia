-- Prove2me | Theorems.hex_2b.hex_85.Thm_LateralTheory_E_LeafCoordsPointResPf_LeafCoordsPointRes_of
-- name    : LateralTheory.E.LeafCoordsPointResPf.LeafCoordsPointRes_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:00:08.492627+00:00
-- url     : https://prove2.me/theorems/2b85cd33-dd79-5939-92f8-401203f5ab4b
-- title:
--   Leaf Coords Point Res Pf: Leaf Coords Point Res of
-- statement:
--   The Leaf Coords Point Res Pf construction uses the Leaf Coords Point Res of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPf.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPf.lean#L22-L26

import Definitions.hex_d7.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPf
import Definitions.hex_d0.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointResPf
open LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPointPf
open scoped TensorProduct

theorem LateralTheory.E.LeafCoordsPointResPf.LeafCoordsPointRes_of (hT : LeafResT) (hY : LeafResY) : LeafCoordsPointRes := by sorry
