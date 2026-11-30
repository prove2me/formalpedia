-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.conj_residue_off_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:04:26.29788+00:00
-- url     : https://prove2.me/submissions/7df0e585-df18-4f4b-8eed-605c5115070e

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_c9.hex_39.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_eU_apply
import Theorems.hex_ec.hex_b4.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_conj_residue_matrix_apply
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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
variable {X : Type} [AddCommGroup X] [Module ℂ X]
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution (b : S) (d : ℂ) (x u : Wd.Ix S) (hu : u b ≠ 1) :
    (Wd.Rht0 b d : Wd.M2 (Wd.SlopeTestRemainingChoices S ℂ)) 0 1 x u = 0 := by
  rw [conj_residue_matrix_apply, eU_apply]
  simp [hu]
end Formalism.FourierDecayAlt.P.Dx1.LZ
