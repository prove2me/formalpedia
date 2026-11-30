-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.SplitM.tskew_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:45:02.23972+00:00
-- url     : https://prove2.me/submissions/1f8dacb3-4b5a-4657-ad68-b03d99d62510

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_15.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwistedIsRealOrderLattice
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_21.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerSplit
import Definitions.hex_d2.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerPairs
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerParabolicCoordinates
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_a0.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFourthCondition
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Theorems.hex_8f.hex_fe.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitM_continuous_upper
import Theorems.hex_08.hex_b3.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitM_continuous_skew
import Theorems.hex_68.hex_86.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitM_measurePreserving_third_level_map
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.SplitM
open Formalism.FourierDecayAlt.P.Dx2.Split
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.Dx2.SplitM
theorem _root_.solution : MeasurePreserving (fun p : Bs k j ρ × Fs k j ρ => (p.1, lev3 p.1 p.2)) volume volume := by
  haveI h1 : SigmaFinite (volume : Measure (G.UT j → ℂ)) := inferInstance
  haveI h2 : SigmaFinite (volume : Measure (U.RC k j ρ)) := inferInstance
  haveI h3 : SigmaFinite (volume : Measure (Bs k j ρ)) := inferInstance
  haveI h4 : SigmaFinite (volume : Measure (Fs k j ρ)) := inferInstance
  rw [Measure.volume_eq_prod]
  refine (MeasurePreserving.id volume).skew_product (g := fun b f => lev3 b f) ?_ ?_
  · haveI : BorelSpace ((Fin j → ℂ) × (Fin (2 * ρ + k + 1) → ℂ)) := Prod.borelSpace
    haveI : BorelSpace (((Fin j → ℂ) × (Fin (2 * ρ + k + 1) → ℂ)) × (Fin j → ℂ)) := Prod.borelSpace
    haveI : BorelSpace (Fs k j ρ) := Prod.borelSpace
    haveI : BorelSpace ((G.UT j → ℂ) × (Fin j → ℝ)) := Prod.borelSpace
    haveI : BorelSpace (U.RC k j ρ) := Prod.borelSpace
    haveI : BorelSpace (Bs k j ρ) := Prod.borelSpace
    haveI : BorelSpace (Bs k j ρ × Fs k j ρ) := Prod.borelSpace
    apply Continuous.measurable
    have hu : Continuous fun p : Bs k j ρ × Fs k j ρ => G.upper p.1.2 := continuous_upper.comp (by fun_prop)
    have hs : Continuous fun p : Bs k j ρ × Fs k j ρ => U.skewOf p.1.1.2 := continuous_skew.comp (by fun_prop)
    unfold lev3 lev2 lev1 unipotentTranslateCoord ncf q2f
    fun_prop
  · exact Filter.Eventually.of_forall fun b => (measurePreserving_third_level_map b).map_eq
end Formalism.FourierDecayAlt.P.Dx2.SplitM
