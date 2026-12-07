-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.kroneckerChar_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:34:02.900339+00:00
-- url     : https://prove2.me/submissions/a2fdc844-2a2c-49e7-953f-dd6555125df5

import Mathlib
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
import Definitions.hex_f6.hex_1f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticHurwitzZero
import Definitions.hex_6b.hex_f9.Def_GroundTheory_GlobalFields_Artin_ConductorInduction
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
import Definitions.hex_90.hex_b4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticConductor
import Theorems.hex_c7.hex_d2.Thm_GroundTheory_Global_Quadratic_changeLevel_of_eq_ne_one
import Theorems.hex_2f.hex_ef.Thm_GroundTheory_Global_Quadratic_kronecker_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module GroundTheory.LocalField NumberField.InfinitePlace NumberField.Units
open scoped Real
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution : kroneckerChar K ≠ 1 :=
  changeLevel_of_eq_ne_one (level_eq K) _ (kronecker_ne_one K)
end GroundTheory.Global.Quadratic
