-- Prove2me | solution 1 for GlobalTheory.T.cohomology_shape_of_tate_duality_euler
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:33:52.265639+00:00
-- url     : https://prove2.me/submissions/3851d5bb-26d5-4d18-b231-73035695a155

import Mathlib
import Definitions.hex_a3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CohomologyShapeOfTateDualityEuler
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_52.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CohomologyShapeOfTateDualityEulerStatement
import Theorems.hex_39.hex_77.Thm_GlobalTheory_ShapeNeg_shapeG_of_localDuality


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ReciprocityTheory.ChartRestriction.T2.ShapeG := by
  first | exact @GlobalTheory.ShapeNeg.shapeG_of_localDuality | exact GlobalTheory.ShapeNeg.shapeG_of_localDuality | (intros; apply GlobalTheory.ShapeNeg.shapeG_of_localDuality <;> assumption)
end _root_.GlobalTheory.T
