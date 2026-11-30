-- Prove2me | solution 1 for LateralTheory.E.LeafCoordsPointResPf.LeafResDimQ_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:09:48.92402+00:00
-- url     : https://prove2.me/submissions/ea63b67d-8446-427c-bf7b-35050bb23b97

import Definitions.hex_35.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfNu
import Definitions.hex_f7.hex_81.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfY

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
namespace LateralTheory.E.LeafCoordsPointResPf
theorem _root_.solution (h : LeafResDimQe) : LeafResDimQ := by
  intro d e A B _ _ _ I hB hBI P _ hIP
  exact (h d e A B I hB hBI P hIP).ge
end LateralTheory.E.LeafCoordsPointResPf
