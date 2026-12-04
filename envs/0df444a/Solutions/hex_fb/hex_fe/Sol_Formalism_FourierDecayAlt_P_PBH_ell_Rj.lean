-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBH.ell_Rj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:02:12.579342+00:00
-- url     : https://prove2.me/submissions/6c65fad0-e145-4c37-8dbf-bb412d219e51

import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
import Theorems.hex_44.hex_21.Thm_Formalism_FourierDecayAlt_P_PBH_ell_uni
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_d4.hex_12.Thm_Formalism_FourierDecayAlt_P_Ux2_block3_apply
import Theorems.hex_1c.hex_ef.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_apply
import Theorems.hex_b9.hex_27.Thm_Formalism_FourierDecayAlt_P_Ux4_block3_apply
import Theorems.hex_cf.hex_90.Thm_Formalism_FourierDecayAlt_P_Ux6_block3_apply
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


section
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
namespace Formalism.FourierDecayAlt.P.PBH
variable {k : ℕ}

end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
section chars
open Dx2.Split
private theorem hpk_apply_zero_col (ρ : ℕ) (c : Fin (2 * (1 + ρ) + k + 1)) :
    Formalism.QuantumDeterminants.Hpk k (1 + ρ) c ⟨0, by omega⟩ = if c = ⟨2 * (1 + ρ) + k, by omega⟩ then 1 else 0 := by
  unfold Formalism.QuantumDeterminants.Hpk
  split_ifs <;> (try simp only [Fin.ext_iff, Fin.val_mk] at *) <;> first | rfl | (exfalso; omega)
end chars
end Formalism.FourierDecayAlt.P.PBH
namespace Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
end Formalism.FourierDecayAlt.P.PBH
end
end

set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}
open Dx2.Split
namespace Formalism.FourierDecayAlt.P.PBH
theorem _root_.solution (x : U.RC k j (1 + ρ)) (z : Fin (2 * (j + (1 + ρ)) + k + 1) → ℂ) (hz : inWb k (j + (1 + ρ)) z) :
    ell k (j + (1 + ρ)) z (U.Rn k j (1 + ρ) x) = if h : 0 < j then -star (cb x ⟨0, h⟩) else 0 := by
  unfold U.Rn
  rw [ell_uni z hz]
  by_cases hj : 0 < j
  · rw [dif_pos hj, dif_pos hj, dif_pos (show 0 < 1 + ρ by omega)]
    rw [Matrix.neg_apply, neg_inj]
    simp only [Matrix.mul_apply, G.wMat, Matrix.of_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Matrix.conjTranspose_apply, hpk_apply_zero_col, mul_ite, mul_one, mul_zero]
    simp only [cb]
    rw [show (⟨2 * (1 + ρ) + k, by omega⟩ : Fin (2 * (1 + ρ) + k + 1)) = U.eB k 1 ρ (Sum.inr 0) from
        Fin.ext (by simp [U.eB] <;> omega),
      show (⟨j - 1, by omega⟩ : Fin j).rev = ⟨0, hj⟩ from Fin.ext (by simp [Fin.val_rev] <;> omega)]
  · rw [dif_neg hj, dif_neg hj]
end Formalism.FourierDecayAlt.P.PBH
