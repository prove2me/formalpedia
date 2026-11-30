-- Prove2me | solution 1 for GlobalTheory.MinorFrame.fockL_rsub_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-24T22:20:26.462059+00:00
-- url     : https://prove2.me/submissions/6906973a-f05c-4fe8-8587-1149d5e954ba

import Mathlib
import Definitions.hex_82.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetGNeZero
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_d2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPairingLinearSubstitutionAdjoint
import Theorems.hex_73.hex_a5.Thm_GlobalTheory_MinorFrame_constantCoeff_rsub
import Theorems.hex_52.hex_46.Thm_GlobalTheory_MinorFrame_pderiv_rsub
import Theorems.hex_1c.hex_d5.Thm_Formalism_L2_DIV_fockL_C_left
import Theorems.hex_db.hex_a9.Thm_Formalism_L2_DIV_fockL_X_pderiv
import Theorems.hex_88.hex_f8.Thm_GlobalTheory_MinorFrame_rsub_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Matrix Formalism.L2.DIV
open GlobalTheory GlobalTheory.MinorFrame
variable {σ σ' : Type} [Fintype σ] [Fintype σ']
namespace GlobalTheory.MinorFrame
theorem _root_.solution (M : Matrix σ' σ ℂ) (F : MvPolynomial σ ℂ) (F' : MvPolynomial σ' ℂ) :
    fockL (rsub M F) F' = fockL F (rsub Mᴴ F') := by
  classical
  induction F using MvPolynomial.induction_on generalizing F' with
  | C a => rw [algHom_C, algebraMap_eq, fockL_C_left, fockL_C_left, constantCoeff_rsub]
  | add p q hp hq => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq]
  | mul_X p v hp =>
    have e1 : rsub M (p * X v) = ∑ w, M w v • (X w * rsub M p) := by
      rw [map_mul, rsub_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_eq_C_mul]; ring
    rw [e1, map_sum, LinearMap.sum_apply]
    simp_rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, fockL_X_pderiv, hp]
    rw [mul_comm p, fockL_X_pderiv, pderiv_rsub, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← smul_eq_C_mul, map_smul, Matrix.conjTranspose_apply, starRingEnd_apply]
end GlobalTheory.MinorFrame
