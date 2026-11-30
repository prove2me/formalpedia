-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.W4.column_first_insert_matrix_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:44:46.970929+00:00
-- url     : https://prove2.me/submissions/4a55a16a-e4d4-41d8-8399-a0ac8132df0e

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
import Definitions.hex_5c.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairOperatorCommute
import Definitions.hex_ef.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftMatrixTransferConjTransposeCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4c.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatrixUnitZeroZeroEqInsert
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.W4
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.Fr4
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.W4
theorem _root_.solution {a : S} (X G : SlopeTestRemainingChoices S A) (hG : FreeOf a G) (e : Ix S) :
    (X * G) e e1 = (X * (eU a 0 0 : SlopeTestRemainingChoices S A) * G) e e1 := by
  rw [mul_assoc X (eU a 0 0) G, (hG 0 0).eq, ← mul_assoc]
  symm
  rw [Matrix.mul_apply (N := (eU a 0 0 : SlopeTestRemainingChoices S A)), Finset.sum_eq_single e1]
  · simp [Wd.eU, Wd.e1]
  · intro y _ hy
    simp only [Wd.eU, Matrix.of_apply]
    rw [if_neg, mul_zero]
    rintro ⟨h1, _, h3⟩
    apply hy
    funext b
    by_cases hb : b = a
    · subst hb
      simpa [Wd.e1] using h1
    · simpa [Wd.e1] using h3 b hb
  · simp
end Formalism.FourierDecayAlt.P.TLA.W4
