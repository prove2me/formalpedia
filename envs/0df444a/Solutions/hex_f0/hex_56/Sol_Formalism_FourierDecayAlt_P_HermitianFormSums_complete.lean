-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.HermitianFormSums.complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T03:41:07.665359+00:00
-- url     : https://prove2.me/submissions/ce3c103a-b63d-4e35-9eb2-5d4c16179cd0

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_ff.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AnisotropicColumnSums
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Theorems.hex_a7.hex_22.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_inWb_sum
import Theorems.hex_d7.hex_2b.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_sum_mdim
import Theorems.hex_b2.hex_33.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_bcol_inWb
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_mdim_last
import Theorems.hex_a1.hex_2e.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_sum_last
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.HermitianFormSums
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.HermitianFormSums
theorem _root_.solution {x : Fin (2 * r + k + 1) → ℂ} {Bs : Fin k → Fin (2 * r + k + 1) → ℂ} (hx : inWb k r x)
    (hxx : herm (Hpk k r) x x ≠ 0) (hB : IsFrameOf k r [x] Bs) {v : Fin (2 * r + k + 1) → ℂ} (hv : inWb k r v) :
    v = ∑ a, herm (Hpk k r) v (Bs a) • Bs a + (herm (Hpk k r) v x * (herm (Hpk k r) x x)⁻¹) • x := by
  set P : Matrix (Fin (mdim k r (Fin.last r))) (Fin (mdim k r (Fin.last r))) ℂ :=
    Matrix.of fun c j => AnisotropicColumnSums.bcol k r x Bs j (posL k r (Fin.last r) c) with hP
  set Q : Matrix (Fin (mdim k r (Fin.last r))) (Fin (mdim k r (Fin.last r))) ℂ :=
    Matrix.of fun j d => herm (Hpk k r) (bvec (posL k r (Fin.last r) d)) (AnisotropicColumnSums.bcol k r x Bs j) * AnisotropicColumnSums.nrm k r x j
    with hQ
  have hQP : Q * P = 1 := by
    ext j j'
    rw [Matrix.mul_apply, Matrix.one_apply, ← AnisotropicColumnSums.gram hxx hB j j', ← AnisotropicColumnSums.sum_last (AnisotropicColumnSums.bcol_inWb hx hB j'),
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d _
    simp only [hP, hQ, Matrix.of_apply]
    ring
  have hPQ : P * Q = 1 := mul_eq_one_comm.1 hQP
  have key : v = ∑ j : Fin (mdim k r (Fin.last r)),
      (herm (Hpk k r) v (AnisotropicColumnSums.bcol k r x Bs j) * AnisotropicColumnSums.nrm k r x j) • AnisotropicColumnSums.bcol k r x Bs j := by
    funext p
    by_cases hp : p.val < r ∨ r + k < p.val
    · rw [hv p hp, inWb_sum _ _ _ (AnisotropicColumnSums.bcol_inWb hx hB) p hp]
    · obtain ⟨c, rfl⟩ : ∃ c, posL k r (Fin.last r) c = p := by
        refine ⟨⟨p.val - r, by rw [AnisotropicColumnSums.mdim_last]; omega⟩, Fin.ext ?_⟩
        simp only [posL, Fin.val_last]
        omega
      have h1 : ((P * Q) *ᵥ fun d => v (posL k r (Fin.last r) d)) c = v (posL k r (Fin.last r) c) := by
        rw [hPQ, Matrix.one_mulVec]
      rw [← h1, ← Matrix.mulVec_mulVec, Finset.sum_apply]
      show ∑ j, P c j * (Q *ᵥ fun d => v (posL k r (Fin.last r) d)) j = _
      apply Finset.sum_congr rfl
      intro j _
      have h2 : (Q *ᵥ fun d => v (posL k r (Fin.last r) d)) j =
          herm (Hpk k r) v (AnisotropicColumnSums.bcol k r x Bs j) * AnisotropicColumnSums.nrm k r x j := by
        rw [← AnisotropicColumnSums.sum_last hv, Finset.sum_mul]
        show ∑ d, Q j d * v (posL k r (Fin.last r) d) = _
        apply Finset.sum_congr rfl
        intro d _
        simp only [hQ, Matrix.of_apply]
        ring
      rw [h2]
      simp only [hP, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have h3 := sum_mdim (k := k) (r := r) (fun i : ℕ =>
    if h : i < k then herm (Hpk k r) v (Bs ⟨i, h⟩) • Bs ⟨i, h⟩
    else (herm (Hpk k r) v x * (herm (Hpk k r) x x)⁻¹) • x)
  have h4 : ∀ j : Fin (mdim k r (Fin.last r)),
      (herm (Hpk k r) v (AnisotropicColumnSums.bcol k r x Bs j) * AnisotropicColumnSums.nrm k r x j) • AnisotropicColumnSums.bcol k r x Bs j =
      if h : j.val < k then herm (Hpk k r) v (Bs ⟨j.val, h⟩) • Bs ⟨j.val, h⟩
      else (herm (Hpk k r) v x * (herm (Hpk k r) x x)⁻¹) • x := by
    intro j
    unfold AnisotropicColumnSums.bcol AnisotropicColumnSums.nrm
    split_ifs with h
    · rw [mul_one]
    · rfl
  rw [Finset.sum_congr rfl fun j _ => h4 j, h3] at key
  simpa using key
end Formalism.FourierDecayAlt.P.HermitianFormSums
