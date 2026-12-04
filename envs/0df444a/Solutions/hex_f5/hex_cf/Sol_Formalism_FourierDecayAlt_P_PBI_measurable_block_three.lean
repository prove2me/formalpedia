-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBI.measurable_block_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:54:03.573787+00:00
-- url     : https://prove2.me/submissions/277fb8db-f115-4f1a-b108-dd624560297c

import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_6f.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsOpenDetBottomLeftNeZero
import Theorems.hex_14.hex_9b.Thm_Formalism_FourierDecayAlt_P_PBI_ms_fromBlocks
import Theorems.hex_75.hex_b7.Thm_Formalism_FourierDecayAlt_P_PBI_ms_fromRows
import Theorems.hex_3e.hex_4e.Thm_Formalism_FourierDecayAlt_P_PBI_ms_fromCols
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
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
    {A11 : E → Matrix (Fin j) (Fin j) ℂ} {A12 : E → Matrix (Fin j) (Fin (2 * ρ + k + 1)) ℂ}
    {A13 : E → Matrix (Fin j) (Fin j) ℂ} {A21 : E → Matrix (Fin (2 * ρ + k + 1)) (Fin j) ℂ} {A22 : E → B.Mat k ρ}
    {A23 : E → Matrix (Fin (2 * ρ + k + 1)) (Fin j) ℂ} {A31 : E → Matrix (Fin j) (Fin j) ℂ}
    {A32 : E → Matrix (Fin j) (Fin (2 * ρ + k + 1)) ℂ} {A33 : E → Matrix (Fin j) (Fin j) ℂ}
    (h11 : MS A11 x) (h12 : MS A12 x) (h13 : MS A13 x) (h21 : MS A21 x) (h22 : MS A22 x) (h23 : MS A23 x)
    (h31 : MS A31 x) (h32 : MS A32 x) (h33 : MS A33 x) :
    MS (fun y => blk3 (k := k) (j := j) (ρ := ρ) (A11 y) (A12 y) (A13 y) (A21 y) (A22 y) (A23 y) (A31 y) (A32 y)
      (A33 y)) x := by
  intro i l
  have h := ms_fromBlocks (ms_fromBlocks h11 h12 h21 h22) (ms_fromRows h13 h23) (ms_fromCols h31 h32) h33
    ((eB k j ρ).symm i) ((eB k j ρ).symm l)
  simpa [blk3, Matrix.reindex_apply, Matrix.submatrix_apply] using h
end Formalism.FourierDecayAlt.P.PBI
