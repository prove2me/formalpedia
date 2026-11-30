-- Prove2me | solution 1 for Formalism.MainNotions.PDVS.towerRallis_of_functionModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:34:29.073395+00:00
-- url     : https://prove2.me/submissions/2c042fb1-80a2-49b9-a5c3-1b63b005bb81

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_80.hex_99.Def_Formalism_SharpRestriction_Divisibility_FunctionModelRallisFromInputs
import Theorems.hex_4b.hex_9e.Thm_Formalism_MainNotions_PDVS_points_of_functionModelRallis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PDVS
open Formalism.BasicNotions MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [instance] Loc2.gaGrp Loc2.msQ
open NumberField IsDedekindDomain
variable {D : D7} {X : ThetaX D}
namespace Formalism.MainNotions.PDVS
theorem _root_.solution (R : Loc3 D X) (h : FunctionModelRallisFromInputs D X R) : TowerRallisLemma D X R :=
  fun hA ht => points_of_functionModelRallis R (h hA) ht
end Formalism.MainNotions.PDVS
