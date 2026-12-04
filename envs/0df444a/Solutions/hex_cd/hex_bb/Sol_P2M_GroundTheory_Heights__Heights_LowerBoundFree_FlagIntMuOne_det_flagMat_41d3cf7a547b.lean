-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_det_flagMat_41d3cf7a547b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:36:20.21484+00:00
-- url     : https://prove2.me/submissions/c1070773-42f3-4780-9532-3f44a3b8e00a

import Mathlib
import Definitions.hex_50.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntMuOneDet
import Theorems.hex_60.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_det_invFactMat_3131b2e5ddd7
import Theorems.hex_7b.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_blockSwap_castAdd_b150664b6fd4
import Theorems.hex_d5.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_blockSwap_natAdd_b59ed4958f78
import Theorems.hex_45.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagIntMuOne_sign_blockSwap_4b85c9765404

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
open Matrix Finset
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
theorem _root_.solution (j m : ℕ) :
    (flagMat j m).det = (-1) ^ (j * m) * ∏ i : Fin m, ((i : ℕ).factorial : ℚ) / ((j + i : ℕ).factorial : ℚ) := by
  have h1 := det_permute' (blockSwap j m) (flagMat j m)
  have h2 : ((flagMat j m).submatrix id (blockSwap j m)).det = (invFactMat j m).det := by
    rw [← det_submatrix_equiv_self finSumFinEquiv]
    have : ((flagMat j m).submatrix id (blockSwap j m)).submatrix finSumFinEquiv finSumFinEquiv =
        fromBlocks 1 0 (Matrix.of fun r k => flagMat j m (Fin.natAdd j r) (blockSwap j m (Fin.castAdd m k)))
          (invFactMat j m) := by
      ext (i | r) (k | r')
      · simp only [submatrix_apply, id, finSumFinEquiv_apply_left, fromBlocks_apply₁₁, flagMat, of_apply,
          Fin.val_castAdd, blockSwap_castAdd, Matrix.one_apply, Fin.ext_iff]
        rw [if_pos i.isLt]
        by_cases h : (i : ℕ) = k
        · rw [if_pos (by omega), if_pos h]
        · rw [if_neg (by omega), if_neg h]
      · simp only [submatrix_apply, id, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
          fromBlocks_apply₁₂, flagMat, of_apply, Fin.val_castAdd, blockSwap_natAdd, Matrix.zero_apply]
        rw [if_pos i.isLt, if_neg (by omega)]
      · simp
      · simp only [submatrix_apply, id, finSumFinEquiv_apply_right, fromBlocks_apply₂₂, flagMat, of_apply,
          Fin.val_natAdd, blockSwap_natAdd, invFactMat]
        rw [if_neg (by omega)]
    rw [this, det_fromBlocks_zero₁₂, det_one, one_mul]
  rw [h2, sign_blockSwap, det_invFactMat] at h1
  push_cast at h1
  have hs : ((-1 : ℚ) ^ (j * m)) * (-1) ^ (j * m) = 1 := by rw [← mul_pow]; simp
  linear_combination (-((-1 : ℚ) ^ (j * m))) * h1 - (flagMat j m).det * hs
end GroundTheory.Heights₂.Heights.LowerBoundFree.FlagIntMuOne
