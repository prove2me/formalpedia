-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.z0_RRop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:54:19.132868+00:00
-- url     : https://prove2.me/submissions/bbd1a880-5448-4b26-8518-83b8df7879f1

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_a8.hex_0c.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_zero_operator_zero
import Theorems.hex_90.hex_cb.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_z0_one
import Theorems.hex_07.hex_9e.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_z0_mul
import Theorems.hex_ee.hex_1e.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_z0_sum
import Theorems.hex_97.hex_d8.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_z0_TTop
import Theorems.hex_70.hex_e6.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_z0_insOp
import Theorems.hex_ba.hex_bf.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_RRop_nil
import Theorems.hex_de.hex_63.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_RRop_cons

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
variable {X : Type} [AddCommGroup X] [Module ℂ X] {S : Type} [Fintype S] [DecidableEq S]
  {QQ : ℂ → Wd.M2 (Op X)}
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution (hQ : ∀ Y a b, Z0 (QQ Y a b)) :
    ∀ (w : List (Wd.Letter ℂ S)) (x y : Wd.Ix S), Z0 (RRop QQ w x y)
  | [], x, y => by rw [RRop_nil]; split_ifs; exact z0_one; exact zero_operator_zero
  | l :: w, x, y => by
    rw [RRop_cons]
    refine z0_sum _ _ fun u _ => z0_mul (solution hQ w _ _) (z0_insOp _ _ ?_ _ _)
    intro i j x y
    split_ifs
    · exact z0_TTop hQ _ _ _ _ _ _
    · exact z0_TTop hQ _ _ _ _ _ _
end Formalism.FourierDecayAlt.P.Dx1.LZ
