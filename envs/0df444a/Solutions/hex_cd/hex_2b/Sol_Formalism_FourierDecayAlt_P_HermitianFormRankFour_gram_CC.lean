-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.HermitianFormRankFour.gram_CC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T04:15:44.280001+00:00
-- url     : https://prove2.me/submissions/41693c16-664f-4df9-8f15-03dd05e8a2e9

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_6e.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormRankFour
import Theorems.hex_1b.hex_e2.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_herm_e_left
import Theorems.hex_ef.hex_5b.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_herm_es_left
import Theorems.hex_cf.hex_a3.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_bvec_ee
import Theorems.hex_ab.hex_70.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_bvec_ss
import Theorems.hex_c9.hex_af.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_bvec_es
import Theorems.hex_6d.hex_96.Thm_Formalism_FourierDecayAlt_P_HermitianFormRankFour_bvec_se
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Finset Filter Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
namespace HermitianFormRankFour
section L2
open scoped Matrix.Norms.L2Operator
end L2
section Core
variable {N K J : Type} [Fintype N] [Fintype K] [Fintype J] [DecidableEq N] [DecidableEq K] [DecidableEq J]
variable {V : Matrix N K ℂ} {C : Matrix N J ℂ} {Vd : Matrix K N ℂ} {Cd : Matrix J N ℂ}
end Core
section Geo
variable {k r : ℕ}
private theorem hpk_symm_lemma_3 (k r : ℕ) (t u : Fin (2 * r + k + 1)) : Hpk k r u t = Hpk k r t u := by
  have := t.isLt
  have := u.isLt
  simp only [Hpk, Fin.ext_iff]
  split_ifs <;> first | rfl | omega
private theorem hpk_star_lemma_4 (k r : ℕ) (t u : Fin (2 * r + k + 1)) : star (Hpk k r t u) = Hpk k r t u := by
  simp only [Hpk]
  split_ifs <;> simp
private theorem herm_symm_lemma_5 (v w : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) v w = star (herm (Hpk k r) w v) := by
  simp only [herm, dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', star_star, hpk_star_lemma_4, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
  rw [hpk_symm_lemma_3]
  ring
private theorem herm_smul_right_lemma_6 (v w : Fin (2 * r + k + 1) → ℂ) (c : ℂ) :
    herm (Hpk k r) v (c • w) = star c * herm (Hpk k r) v w := by
  simp only [herm, star_smul, smul_dotProduct, smul_eq_mul]
private theorem wb_es_lemma_7 {v : Fin (2 * r + k + 1) → ℂ} (hv : inWb k r v) (c : Fin r) : v (esI k r c) = 0 :=
  hv _ (Or.inr (by have := c.isLt; show r + k < 2 * r + k - c.val; omega))
private theorem wb_e_lemma_8 {v : Fin (2 * r + k + 1) → ℂ} (hv : inWb k r v) (c : Fin r) : v (eI k r c) = 0 :=
  hv _ (Or.inl c.isLt)
end Geo
end HermitianFormRankFour
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end Formalism.FourierDecayAlt.P
end
end

set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
open Formalism.FourierDecayAlt.P.HermitianFormRankFour
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.HermitianFormRankFour
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hzz : herm (Hpk k r) z z ≠ 0) (i j : JJ r) :
    herm (Hpk k r) (cvec k r z j) (cvec' k r z i) = if i = j then 1 else 0 := by
  rcases i with a | a | u <;> rcases j with b | b | v <;> simp only [cvec, cvec']
  · rw [herm_e_left, bvec_ss]
    split_ifs <;> simp_all
  · rw [herm_es_left, bvec_se, star_zero]
    simp
  · rw [herm_symm_lemma_5, herm_es_left, wb_e_lemma_8 hz a, star_zero, star_zero]
    simp
  · rw [herm_e_left, bvec_es, star_zero]
    simp
  · rw [herm_es_left, bvec_ee]
    split_ifs <;> simp_all
  · rw [herm_symm_lemma_5, herm_e_left, wb_es_lemma_7 hz a, star_zero, star_zero]
    simp
  · rw [herm_smul_right_lemma_6, herm_e_left, wb_es_lemma_7 hz b, star_zero, mul_zero]
    simp
  · rw [herm_smul_right_lemma_6, herm_es_left, wb_e_lemma_8 hz b, star_zero, mul_zero]
    simp
  · simp [herm_smul_right_lemma_6, hzz]
end Formalism.FourierDecayAlt.P.HermitianFormRankFour
