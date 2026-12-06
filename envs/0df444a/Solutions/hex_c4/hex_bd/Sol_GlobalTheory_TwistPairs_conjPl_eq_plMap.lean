-- Prove2me | solution 1 for GlobalTheory.TwistPairs.conjPl_eq_plMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:37:08.418534+00:00
-- url     : https://prove2.me/submissions/940e1f88-035c-481a-9d3d-cc3de8bc59f3

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_48.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsValCharTwist
import Definitions.hex_fb.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimitiveHeckeLFunctionInvOfTrivialOnMaxReal
import Definitions.hex_68.hex_92.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftLevelsGoodPrimesProperties
import Definitions.hex_67.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinprodNuValuesTwistOnlyRamifiedEqOne
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal Formalism.BasicNotions Formalism.IndefR.Links GlobalTheory.ChiGrid GlobalTheory.FunObj.SqNum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwistPairs
open Formalism.L2.Host Formalism.L2.Host.CT GlobalTheory.CMVal.InvConj
namespace GlobalTheory.TwistPairs
theorem _root_.solution {D : D7} [IsCMField D.host.E] (P : HeightOneSpectrum (𝓞 D.host.E)) :
    Formalism.DivisionValues.conjPl P = plMap conjE P := by
  apply HeightOneSpectrum.ext
  rw [asIdeal_plMap]
  show P.asIdeal.map (Formalism.DivisionValues.cO D.host.E) = _
  congr 1
  refine RingEquiv.ext fun x => RingOfIntegers.ext ?_
  rfl
end GlobalTheory.TwistPairs
