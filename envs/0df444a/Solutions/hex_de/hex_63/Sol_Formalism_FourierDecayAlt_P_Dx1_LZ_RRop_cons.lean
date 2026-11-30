-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.RRop_cons
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:35:14.078444+00:00
-- url     : https://prove2.me/submissions/c316e6f0-c8ac-4f82-8223-e75468cd7fc0

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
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
variable {X : Type} [AddCommGroup X] [Module ℂ X] {S : Type} [Fintype S] [DecidableEq S]
  {QQ : ℂ → Wd.M2 (Op X)}
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution (l : Wd.Letter ℂ S) (w : List (Wd.Letter ℂ S)) (x y : Wd.Ix S) :
    RRop QQ (l :: w) x y = ∑ u, RRop QQ w x u *
      insOp l.intersection_update_fsHerm_neg_one (if l.plus then TTop QQ w l.pt else (TTop QQ w l.pt).transpose) u y := by
  simp only [RRop, Matrix.mul_apply]
end Formalism.FourierDecayAlt.P.Dx1.LZ
