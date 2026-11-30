-- Prove2me | solution 1 for LateralTheory.E.QuasiFiniteAtDescent.LeafQFAtDescend_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:17:43.182439+00:00
-- url     : https://prove2.me/submissions/7d422752-7ded-4e95-bc1b-096d49224e15

import Definitions.hex_51.hex_38.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadLQFMapVtuPfG
import Definitions.hex_09.hex_40.Def_Development_EtaleCohomology_EtaleSheaves_QuasiFiniteAtOfIsOpenFiber
import Theorems.hex_6f.hex_9e.Thm_LateralTheory_E_QuasiFiniteAtDescent_qf_of_fiberMap
import Theorems.hex_85.hex_73.Thm_LateralTheory_E_LeafPropsDescendPf_BaseChange_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.QuasiFiniteAtDescent
namespace LateralTheory.E.QuasiFiniteAtDescent
theorem _root_.solution : LateralTheory.E.SpreadingOutLocallyQuasiFinite.LeafQFAtDescend := by
  intro CA CB A B γ g vA vB sq hg x hx
  have : LocallyOfFiniteType γ :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq hg
  have sqF := isPullback_fiberToSpecResidueField_of_isPullback sq (γ x)
  have hφ := MorphismProperty.of_isPullback (P := @UniversallyOpen) sqF.flip inferInstance
  refine qf_of_fiberMap γ g vA vB x _ hφ ?_ hx
  exact pullback.lift_fst _ _ _
end LateralTheory.E.QuasiFiniteAtDescent
