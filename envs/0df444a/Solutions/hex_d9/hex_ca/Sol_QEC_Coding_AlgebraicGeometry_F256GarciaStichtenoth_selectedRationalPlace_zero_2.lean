-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.selectedRationalPlace_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:47:15.10565+00:00
-- url     : https://prove2.me/submissions/599df7c3-3c85-4777-a664-819fa5723c0e

import Definitions.hex_30.hex_55.Def_QEC_Coding_AlgebraicGeometry_Towers_BasePlaces
import Definitions.hex_4a.hex_94.Def_QEC_Coding_AlgebraicGeometry_Towers_Recursion
import Definitions.hex_52.hex_44.Def_QEC_Coding_AlgebraicGeometry_Towers_SplitEvaluation
import Definitions.hex_c4.hex_ea.Def_QEC_Coding_AlgebraicGeometry_Towers_SelectedPlaces
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
theorem solution (a : BasePoint) :
    selectedRationalPlace 0 a = baseRationalPlace a := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
