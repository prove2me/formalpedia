-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.heckeCharacter_kroneckerChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:34:05.902867+00:00
-- url     : https://prove2.me/submissions/b3e7fab8-65af-4636-b889-bb671eca03da

import Mathlib
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Definitions.hex_ef.hex_47.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticDirichletConductor
import Definitions.hex_f6.hex_1f.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticHurwitzZero
import Definitions.hex_6b.hex_f9.Def_GroundTheory_GlobalFields_Artin_ConductorInduction
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
import Definitions.hex_90.hex_b4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticConductor
import Theorems.hex_e4.hex_da.Thm_GroundTheory_Global_Quadratic_heckeCharacter_changeLevel_of_eq
import Theorems.hex_29.hex_d7.Thm_GroundTheory_Global_Quadratic_heckeCharacterOfChar_galChar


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
theorem _root_.solution :
    DirichletHecke.heckeCharacter (kroneckerChar K) = heckeCharacterOfChar (galChar K) := by
  rw [kroneckerChar, heckeCharacter_changeLevel_of_eq (level_eq K), heckeCharacterOfChar_galChar]
end GroundTheory.Global.Quadratic
