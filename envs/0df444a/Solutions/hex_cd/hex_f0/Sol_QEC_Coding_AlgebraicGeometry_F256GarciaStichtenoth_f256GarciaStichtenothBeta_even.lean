-- Prove2me | solution 1 for QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.f256GarciaStichtenothBeta_even
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T06:34:59.082871+00:00
-- url     : https://prove2.me/submissions/e27e1344-a0cb-4f35-9499-f12651ed2a2b

import Definitions.hex_db.hex_8d.Def_QEC_Coding_AlgebraicGeometry_Towers_ClosureGenus
import Definitions.hex_af.hex_d5.Def_QEC_Coding_AlgebraicGeometry_Towers_SelectedFibreSeparation
import Definitions.hex_fe.hex_82.Def_QEC_Coding_AlgebraicGeometry_Towers_SourceGaloisWZeroRamification
import Definitions.hex_d6.hex_5a.Def_QEC_Coding_AlgebraicGeometry_Towers_SourceGaloisWRamification
import Definitions.hex_ce.hex_82.Def_QEC_Coding_AlgebraicGeometry_Towers_ExplicitGarciaStichtenothTower
import Theorems.hex_21.hex_97.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_sourceGaloisWInfinityRamificationIndex_even


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
open Filter FunctionFieldDifferential
noncomputable section
attribute [local instance 2500] Algebra.toSMul Algebra.toModule
namespace QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
theorem _root_.solution (i : ℕ) : Even (f256GarciaStichtenothBeta i) :=
  sourceGaloisWInfinityRamificationIndex_even (i + 2)
end QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
