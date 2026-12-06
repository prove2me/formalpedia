-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.level_point_conj_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:48:05.0835+00:00
-- url     : https://prove2.me/submissions/c2311ac3-0046-45d9-a248-01a58cfe5d28

import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
import Theorems.hex_a2.hex_8a.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_adjoint_corner_scaled_single_comm
import Theorems.hex_4b.hex_60.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_hM_blk
import Theorems.hex_e7.hex_26.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_level_point_eq_block_three
import Theorems.hex_16.hex_ef.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_nN_blk
import Theorems.hex_69.hex_9e.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_weyl_corner_scaled_single_comm
import Theorems.hex_f9.hex_8f.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_mul
import Theorems.hex_64.hex_8c.Thm_P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_mul__a8f5f4dd86bd
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r j : ℕ}
theorem solution (hj : j + 1 ≤ r) {Z : Matrix (Fin j) (Fin j) ℂ} (hZ : Z.det ≠ 0) {τ : ℂ} (hτ : τ ≠ 0)
    (γ : B.Mat k (r - (j + 1))) (b : Fin j) (s : ℂ) :
    x0 k r j hj Z τ γ * hM k r j hj (Fin.last j) b.castSucc s =
      nN k r j hj (fun c => s * τ * Z⁻¹ b c) * x0 k r j hj Z τ γ := by
  rw [level_point_eq_block_three, hM_blk, nN_blk, ← castM_mul', ← castM_mul']
  congr 1
  rw [Ux3.block3_mul, Ux3.block3_mul]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [adjoint_corner_scaled_single_comm Z hZ τ s hτ b, weyl_corner_scaled_single_comm Z hZ τ s b]
