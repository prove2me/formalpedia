-- Prove2me | solution 1 for QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.selectedRationalPlace_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T21:33:03.776209+00:00
-- url     : https://prove2.me/submissions/1c685e51-570b-4f07-85fc-ceb38baf9d3e

import Definitions.hex_30.hex_55.Def_QEC_Coding_AlgebraicGeometry_Towers_BasePlaces
import Definitions.hex_4a.hex_94.Def_QEC_Coding_AlgebraicGeometry_Towers_Recursion
import Definitions.hex_52.hex_44.Def_QEC_Coding_AlgebraicGeometry_Towers_SplitEvaluation
import Definitions.hex_c4.hex_ea.Def_QEC_Coding_AlgebraicGeometry_Towers_SelectedPlaces

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
namespace QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
theorem _root_.solution (a : BasePoint) :
    selectedRationalPlace 0 a = baseRationalPlace a := by
  rfl
end QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
