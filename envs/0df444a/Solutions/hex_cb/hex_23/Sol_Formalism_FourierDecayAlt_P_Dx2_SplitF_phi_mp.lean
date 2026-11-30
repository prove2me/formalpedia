-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.SplitF.phi_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:19:48.968492+00:00
-- url     : https://prove2.me/submissions/9350f3e3-5f57-4492-b7ff-e90161ce1061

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
import Theorems.hex_84.hex_19.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitM_T_mp
import Theorems.hex_27.hex_96.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_sf_RC
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.SplitF
open Formalism.FourierDecayAlt.P.Dx2.Split Formalism.FourierDecayAlt.P.Dx2.SplitM Formalism.FourierDecayAlt.P.Dx2.MN
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.Dx2.SplitF
theorem _root_.solution (j ρ : ℕ) [SigmaFinite (D.muN k ρ)] :
    MeasurePreserving (Phi k j ρ)
      ((U.muRC k 1 (j + ρ)).prod ((U.muRC k j ρ).prod ((volume : Measure (G.UT j → ℂ)).prod (D.muN k ρ))))
      ((U.muRC k (j + 1) ρ).prod ((volume : Measure (G.UT (j + 1) → ℂ)).prod (D.muN k ρ))) := by
  haveI : SigmaFinite (volume : Measure (G.UT j → ℂ)) := by rw [MeasureTheory.volume_pi]; infer_instance
  haveI : SigmaFinite (volume : Measure (G.UT (j + 1) → ℂ)) := by rw [MeasureTheory.volume_pi]; infer_instance
  haveI : SigmaFinite (U.muRC k j ρ) := sf_RC j ρ
  haveI : SigmaFinite (U.muRC k 1 (j + ρ)) := sf_RC 1 (j + ρ)
  haveI : SigmaFinite (U.muRC k (j + 1) ρ) := sf_RC (j + 1) ρ
  haveI : SigmaFinite ((U.muRC k j ρ).prod (volume : Measure (G.UT j → ℂ))) := inferInstance
  haveI : SigmaFinite ((U.muRC k 1 (j + ρ)).prod ((U.muRC k j ρ).prod (volume : Measure (G.UT j → ℂ)))) :=
    inferInstance
  haveI : SigmaFinite ((U.muRC k (j + 1) ρ).prod (volume : Measure (G.UT (j + 1) → ℂ))) := inferInstance
  have a1 := (MeasurePreserving.id (U.muRC k 1 (j + ρ))).prod
    (measurePreserving_prodAssoc (U.muRC k j ρ) (volume : Measure (G.UT j → ℂ)) (D.muN k ρ)).symm
  have a2 := (measurePreserving_prodAssoc (U.muRC k 1 (j + ρ)) ((U.muRC k j ρ).prod (volume : Measure (G.UT j → ℂ)))
    (D.muN k ρ)).symm
  haveI : SigmaFinite (volume : Measure (U.RC k 1 (j + ρ) × Bs k j ρ)) :=
    (inferInstance : SigmaFinite ((U.muRC k 1 (j + ρ)).prod ((U.muRC k j ρ).prod (volume : Measure (G.UT j → ℂ)))))
  have a3 := (T_mp (k := k) (j := j) (ρ := ρ)).prod (MeasurePreserving.id (D.muN k ρ))
  have a4 := measurePreserving_prodAssoc (U.muRC k (j + 1) ρ) (volume : Measure (G.UT (j + 1) → ℂ)) (D.muN k ρ)
  have hall := a4.comp (a3.comp (a2.comp a1))
  have e : Phi k j ρ = _ := funext fun z => rfl
  exact hall
end Formalism.FourierDecayAlt.P.Dx2.SplitF
