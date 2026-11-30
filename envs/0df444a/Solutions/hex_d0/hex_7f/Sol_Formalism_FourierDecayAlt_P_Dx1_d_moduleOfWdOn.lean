-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.d_moduleOfWdOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:08:30.418535+00:00
-- url     : https://prove2.me/submissions/318e1759-3ed6-4235-a97a-92f31040aa78

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_00.hex_89.Thm_Formalism_FourierDecayAlt_P_Dx1_corr_RR
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Finset NumberField
open scoped ComplexConjugate Matrix ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.Dx1
theorem _root_.solution : ModuleOfWdOn := by
  unfold ModuleOfWdOn
  intro X _ _ K Y _ _ res A _ _ _ S _ _ φ Qop QQ hQ w x hx a
  have hC := corr_RR K res φ Qop QQ hQ w
  refine ⟨K.sum_mem fun b _ => (hC a b (x b) (hx b)).1, ?_⟩
  simp only [actOp, map_sum]
  exact Finset.sum_congr rfl fun b _ => (hC a b (x b) (hx b)).2
end Formalism.FourierDecayAlt.P.Dx1
