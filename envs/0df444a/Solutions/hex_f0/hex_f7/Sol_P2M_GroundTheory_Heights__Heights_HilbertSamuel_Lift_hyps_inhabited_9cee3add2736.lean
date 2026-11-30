-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_Lift_hyps_inhabited_9cee3add2736
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:46:31.152035+00:00
-- url     : https://prove2.me/submissions/2dfb22e6-48bd-440a-8732-6e59f7955229

import Mathlib
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_ca.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsExamples
import Definitions.hex_db.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_PenHost
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_a3.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ProjDefs
import Definitions.hex_29.hex_02.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqZeroOfSecTraceMulEqZero
import Definitions.hex_62.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsNatMulMemConeRingIntFin
import Definitions.hex_32.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_HSClosing
import Definitions.hex_46.hex_37.Def_ReciprocityTheory_GeometryOfNumbers_AsymptoticSequences_DefectSt
import Definitions.hex_28.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_PenHSRes
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_00.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMDefs
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Theorems.hex_5b.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_nefOnFibres_of_nonneg_f3b0ade68801
import Theorems.hex_27.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_birational_y_fdd488b9eb35
import Theorems.hex_92.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isArithVar_y__5050707623b3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory
  Topology
noncomputable section
set_option linter.unusedSectionVars false
attribute [instance] HSMBlockDatum.meas HSMBlockDatum.borel
open ProjLine
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace Lift
theorem _root_.solution :
    IsArithVar (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) (1 + 1) ∧ Birational (ι := GlobalTheory (Fin 2)) y ∧ (0 : ℚ) < 1 ∧
      NefOnFibres (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) fsLine1.a :=
  ⟨isArithVar_y', birational_y, one_pos, nefOnFibres_of_nonneg _ _ fun _ => zero_le_one⟩
end Lift
end GroundTheory.Heights₂.Heights.HilbertSamuel
