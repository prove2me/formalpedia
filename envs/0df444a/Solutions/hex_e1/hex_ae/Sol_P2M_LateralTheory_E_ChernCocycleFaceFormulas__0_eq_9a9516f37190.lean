-- Prove2me | solution 1 for P2M_LateralTheory_E_ChernCocycleFaceFormulas__0_eq_9a9516f37190
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:55:11.250348+00:00
-- url     : https://prove2.me/submissions/85f8caad-4438-4171-a9f1-f47bae063bdf

import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
import Definitions.hex_31.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassCocycleSecond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernCocycleFaceFormulas
namespace LateralTheory.E.ChernCocycleFaceFormulas
theorem _root_.solution : (SimplexCategory.δ (0 : Fin 3) : SimplexCategory.mk 1 ⟶ SimplexCategory.mk 2) =
    SimplexCategory.subinterval 1 1 (by omega) := by
  ext i; fin_cases i <;> rfl
end LateralTheory.E.ChernCocycleFaceFormulas
