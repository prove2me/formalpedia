-- Prove2me | solution 1 for GlobalTheory.JointHarm.FMul.fockL_lsub_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:46:35.818178+00:00
-- url     : https://prove2.me/submissions/6bdf988b-3e25-4c86-8bd9-dd2e09cecbdf

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_6e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialActionOneMulAdjoint
import Theorems.hex_43.hex_9b.Thm_GlobalTheory_JointHarm_FMul_lsub_X
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_JointHarm_FMul_constantCoeff_lsub
import Theorems.hex_11.hex_bf.Thm_GlobalTheory_JointHarm_FMul_pderiv_lsub
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_1c.hex_d5.Thm_Formalism_L2_DIV_fockL_C_left
import Theorems.hex_db.hex_a9.Thm_Formalism_L2_DIV_fockL_X_pderiv
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.FMul
open MvPolynomial Matrix Formalism.L2.DIV
variable {σ : Type} [Fintype σ]
namespace GlobalTheory.JointHarm.FMul
theorem _root_.solution (M : Matrix σ σ ℂ) (F F' : MvPolynomial σ ℂ) :
    fockL (lsub M F) F' = fockL F (lsub Mᴴ F') := by
  classical
  induction F using MvPolynomial.induction_on generalizing F' with
  | C a => rw [algHom_C, algebraMap_eq, fockL_C_left, fockL_C_left, constantCoeff_lsub]
  | add p q hp hq => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hp, hq]
  | mul_X p v hp =>
    have e1 : lsub M (p * X v) = ∑ w, M w v • (X w * lsub M p) := by
      rw [map_mul, lsub_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_eq_C_mul]; ring
    rw [e1, map_sum, LinearMap.sum_apply]
    simp_rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, fockL_X_pderiv, hp]
    rw [mul_comm p, fockL_X_pderiv, pderiv_lsub, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← smul_eq_C_mul, map_smul, Matrix.conjTranspose_apply, starRingEnd_apply]
end GlobalTheory.JointHarm.FMul
