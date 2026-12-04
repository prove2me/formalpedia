-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCx2.bcGood_tL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T19:46:25.888745+00:00
-- url     : https://prove2.me/submissions/87b539d8-fc57-471d-8967-32791d1182eb

import Definitions.hex_56.hex_52.Def_Formalism_HermitianCurvature_StatementJC
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_9e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsAuxiliaryXi
import Definitions.hex_fc.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BXiAsm
import Definitions.hex_c4.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ZinvBound
import Definitions.hex_89.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SplLen
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_44.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellOrbitSet
import Definitions.hex_6a.hex_ff.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CvRhoOfParts
import Definitions.hex_ba.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiNormalization
import Definitions.hex_eb.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliUnderIntegral
import Definitions.hex_54.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliWordSumExpansion
import Definitions.hex_21.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactSupportFiniteClass
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_a1.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadJFExists
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Theorems.hex_37.hex_3f.Thm_Formalism_FourierDecayAlt_P_JCx2_mn_nice_smul
import Theorems.hex_c9.hex_ae.Thm_Formalism_FourierDecayAlt_P_JCx2_mn_tL_nice
import Theorems.hex_83.hex_3a.Thm_Formalism_FourierDecayAlt_P_JCx2_bc_tL_bessel
import Theorems.hex_76.hex_15.Thm_Formalism_FourierDecayAlt_P_JCx2_bc_tL_local
import Theorems.hex_de.hex_c9.Thm_Formalism_FourierDecayAlt_P_JCx2_bc_JF_smul
import Theorems.hex_cd.hex_a5.Thm_Formalism_FourierDecayAlt_P5_Rad_thr_big
import Theorems.hex_9a.hex_5d.Thm_Formalism_FourierDecayAlt_P_JFxG_thr_big
import Theorems.hex_8c.hex_48.Thm_Formalism_FourierDecayAlt_P_SmoothnessOnGoodSet_isOpen_OmPlus


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx2
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.JF Formalism.FourierDecayAlt.P.BetaSesquilinearity
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {Bs : B.RealPlaceData k r Wp Wq} {ε : ℝ}
namespace Formalism.FourierDecayAlt.P.JCx2
theorem _root_.solution (s : ℂ) (Y : ℂ) (a b : Fin 2) :
    BcGood Bs ε (fun f => s • Q.tL k r Bs.z Bs.z' 0 Y a b f) := by
  refine ⟨fun F hF => mn_nice_smul s (mn_tL_nice Bs ε F Y a b hF), fun F hF h hh => ?_, ?_⟩
  · show B.JF Bs (fun g => s • Q.tL k r Bs.z Bs.z' 0 Y a b F g) h = s • Q.tL k r Bs.z Bs.z' 0 Y a b (B.JF Bs F) h
    rw [bc_JF_smul, bc_tL_bessel Bs hF.1 _ (2 * r + k + 1) le_rfl (P5.Rad.thr_big k r _) (hF.2.1 _ _) Y a b hh]
  · intro f f' hff x hx hxG
    show s • Q.tL k r Bs.z Bs.z' 0 Y a b f x = s • Q.tL k r Bs.z Bs.z' 0 Y a b f' x
    rw [bc_tL_local (P.SmoothnessOnGoodSet.isOpen_OmPlus _ _) Bs.z Bs.z' Y a b f f' hff x hx hxG]
end Formalism.FourierDecayAlt.P.JCx2
