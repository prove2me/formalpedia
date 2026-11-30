-- Prove2me | Theorems.hex_1a.hex_be.Thm_P2M_LateralTheory_E_LeafCoordsPointResPf_LeafCoordsPointRes_of___a1aaed615dca
-- name    : P2M_LateralTheory_E_LeafCoordsPointResPf_LeafCoordsPointRes_of___a1aaed615dca
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T21:02:39.372783+00:00
-- url     : https://prove2.me/theorems/1abe223d-bc03-5b25-821c-0ea1f1a8ca52
-- title:
--   P2 M Lateral Theory E Leaf Coords Point Res Pf Leaf Coords Point Res of   a1aaed615dca: P2 M Lateral Theory E Leaf Coords Point Res Pf Leaf Coords Point Res of   a1aaed615dca
-- statement:
--   The P2 M Lateral Theory E Leaf Coords Point Res Pf Leaf Coords Point Res of   a1aaed615dca construction uses the P2 M Lateral Theory E Leaf Coords Point Res Pf Leaf Coords Point Res of   a1aaed615dca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPfDelta.lean#L95-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPfDelta.lean#L95-L96

import Definitions.hex_d0.hex_7b.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPf
import Definitions.hex_f6.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfDelta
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
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (I : Ideal B) (P : Ideal B) [P.IsPrime]

theorem P2M_LateralTheory_E_LeafCoordsPointResPf_LeafCoordsPointRes_of___a1aaed615dca (hS : LeafResSpanD) (hY : LeafResY) : LeafCoordsPointRes := by sorry

alias «LateralTheory».«E».«LeafCoordsPointResPf».«LeafCoordsPointRes_of''» := P2M_LateralTheory_E_LeafCoordsPointResPf_LeafCoordsPointRes_of___a1aaed615dca
