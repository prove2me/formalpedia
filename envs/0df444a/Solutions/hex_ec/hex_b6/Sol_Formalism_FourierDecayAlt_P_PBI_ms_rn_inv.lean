-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.ms_rn_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T17:41:28.902302+00:00
-- url     : https://prove2.me/submissions/935e3ae5-7c65-4aa2-b744-b83c42299d87

import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_6f.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDetBottomLeftNeZero
import Theorems.hex_9e.hex_9c.Thm_Formalism_FourierDecayAlt_P_PBI_ms_neg
import Theorems.hex_fd.hex_76.Thm_Formalism_FourierDecayAlt_P_PBI_ms_csmul
import Theorems.hex_f5.hex_cf.Thm_Formalism_FourierDecayAlt_P_PBI_measurable_block_three
import Theorems.hex_3a.hex_77.Thm_Formalism_FourierDecayAlt_P_PBI_ms_skewOfCoords
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_93.hex_18.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_add
import Theorems.hex_54.hex_e4.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_conjT
import Theorems.hex_93.hex_eb.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_const
import Theorems.hex_f2.hex_29.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_mul
import Theorems.hex_3d.hex_c5.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_ms_sub
import Theorems.hex_70.hex_71.Thm_Formalism_FourierDecayAlt_P_Ux3_rn_eq
import Theorems.hex_eb.hex_73.Thm_Formalism_FourierDecayAlt_P_Ux3_uni_inv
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U Formalism.FourierDecayAlt.P.Ux3 Formalism.FourierDecayAlt.P.PBI.Sm
open scoped ComplexConjugate
noncomputable section
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {C : E → Matrix (Fin (2 * ρ + k + 1)) (Fin j) ℂ} {S : E → Matrix (Fin j) (Fin j) ℂ} (hC : MS C x) (hS : MS S x) :
    MS (fun y => (Rn k j ρ (Matrix.of.symm (C y), skewCoords (S y)))⁻¹) x := by
  simp only [rn_eq, uni_inv, Equiv.apply_symm_apply]
  have ha := ms_neg (ms_mul (ms_mul (ms_const (G.wMat j)) (ms_conjT hC)) (ms_const (Hpk k ρ)))
  have hb := ms_mul (ms_const (G.wMat j)) (ms_add (ms_csmul (-(1 / 2 : ℂ))
    (ms_mul (ms_mul (ms_conjT hC) (ms_const (Hpk k ρ))) hC)) (ms_skewOfCoords hS))
  exact measurable_block_three (ms_const _) (ms_neg ha) (ms_sub (ms_mul ha hC) hb) (ms_const _) (ms_const _) (ms_neg hC)
    (ms_const _) (ms_const _) (ms_const _)
end Formalism.FourierDecayAlt.P.PBI
