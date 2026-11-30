-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.LZ.free_TTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:53:28.953625+00:00
-- url     : https://prove2.me/submissions/3bd1780a-7938-4693-ae23-2b1d9d12d14f

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_94.hex_5a.Thm_P2M_Formalism_FourierDecayAlt_P_Dx1_LZ_zero_mul__6f194a80257c
import Theorems.hex_11.hex_5a.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_cOp_zero_mul
import Theorems.hex_69.hex_54.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_mul_cOp_zero
import Theorems.hex_8b.hex_a4.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_cOp_mul_zero
import Theorems.hex_30.hex_66.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_residue_matrix_other_site
import Theorems.hex_0f.hex_2d.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_conj_residue_other_site
import Theorems.hex_d4.hex_35.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_TTop_nil
import Theorems.hex_6b.hex_75.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_TTop_plus
import Theorems.hex_af.hex_05.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_TTop_minus
import Theorems.hex_97.hex_d8.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_z0_TTop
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
variable (QQ : ℂ → Wd.M2 (Op X))
variable {QQ}
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution (hQ : ∀ Y a b, Z0 (QQ Y a b)) :
    ∀ (w : List (Wd.Letter ℂ S)) (a : S), a ∉ w.map Wd.Letter.intersection_update_fsHerm_neg_one →
      ∀ (Y : ℂ) (i j : Fin 2), Free a (TTop QQ w Y i j)
  | [], a, _, Y, i, j => fun x y hxy => by
    have hne : x ≠ y := fun e => hxy (by rw [e])
    rw [TTop_nil, if_neg hne]
  | l :: w, a, ha, Y, i, j => fun x y hxy => by
    have ha1 : a ≠ l.intersection_update_fsHerm_neg_one := fun e => ha (by simp [e])
    have ha2 : a ∉ w.map Wd.Letter.intersection_update_fsHerm_neg_one := fun h => ha (List.mem_cons_of_mem _ h)
    cases hl : l.plus
    · rw [TTop_minus QQ l w Y hl]
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun u _ => ?_
      by_cases hxu : x a = u a
      · rw [solution hQ w a ha2 Y m j u y (by rw [← hxu]; exact hxy), cOp_mul_zero]
      · rw [conj_residue_other_site ha1 _ _ _ hxu, cOp_zero_mul]
    · rw [TTop_plus QQ l w Y hl]
      refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun u _ => ?_
      by_cases hxu : x a = u a
      · rw [residue_matrix_other_site ha1 _ _ _ (by rw [← hxu]; exact hxy), mul_cOp_zero (z0_TTop hQ w Y _ _ _ _)]
      · rw [solution hQ w a ha2 Y i m x u hxu, zero_mul']
end Formalism.FourierDecayAlt.P.Dx1.LZ
