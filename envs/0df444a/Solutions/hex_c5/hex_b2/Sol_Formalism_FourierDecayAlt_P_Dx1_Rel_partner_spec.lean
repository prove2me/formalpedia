-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx1.Rel.partner_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:09:38.450863+00:00
-- url     : https://prove2.me/submissions/1b41b0bb-c92a-4ff8-bc83-1b445a2722bd

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_49.hex_1a.Thm_Formalism_FourierDecayAlt_P_Dx1_ptSize_cons
import Theorems.hex_b1.hex_b5.Thm_Formalism_FourierDecayAlt_P_Dx1_partner_spec
import Theorems.hex_43.hex_78.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_ptSize_cons
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants Finset
open scoped ComplexConjugate Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.Rel
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.Dx1.Rel
theorem _root_.solution : ∀ (p : C.LPt) (a : ℕ), a < ptSize p →
    ptPartner p a < ptSize p ∧ ptPartner p (ptPartner p a) = a ∧
    ∀ i, ptEntry p i a = if i = ptPartner p a then ptScal p a else 0
  | [], a, h => by simp [ptSize] at h
  | (s, t) :: rest, a, h => by
    rw [ptSize_cons] at h ⊢
    by_cases ha : a < s
    · have hp : ptPartner ((s, t) :: rest) a = s - 1 - a := by simp [ptPartner, ha]
      rw [hp]
      refine ⟨by omega, ?_, ?_⟩
      · simp only [ptPartner, show s - 1 - a < s by omega, if_true]; omega
      · intro i
        by_cases hi : i < s
        · simp only [ptEntry, ptScal, ha, hi, and_self, if_true]
          split_ifs <;> first | rfl | (exfalso; omega)
        · simp only [ptEntry, ptScal, ha, hi, false_and, and_true, if_false, if_true]
          split_ifs <;> first | rfl | (exfalso; omega)
    · have ih := solution rest (a - s) (by omega)
      have hp : ptPartner ((s, t) :: rest) a = s + ptPartner rest (a - s) := by simp [ptPartner, ha]
      rw [hp]
      refine ⟨by omega, ?_, ?_⟩
      · simp only [ptPartner, show ¬ (s + ptPartner rest (a - s) < s) by omega, if_false]
        rw [show s + ptPartner rest (a - s) - s = ptPartner rest (a - s) by omega, ih.2.1]; omega
      · intro i
        by_cases hi : s ≤ i
        · simp only [ptEntry, ptScal, ha, show ¬ i < s by omega, false_and, and_false, if_false,
            show s ≤ a by omega, hi, and_self, if_true]
          rw [ih.2.2 (i - s)]
          split_ifs <;> first | rfl | (exfalso; omega)
        · simp only [ptEntry, ptScal, ha, show i < s by omega, and_false, hi, false_and, if_false]
          split_ifs <;> first | rfl | (exfalso; omega)
end Formalism.FourierDecayAlt.P.Dx1.Rel
