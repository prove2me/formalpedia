-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.exists_frame_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:08:06.087241+00:00
-- url     : https://prove2.me/submissions/041c0f29-343e-4434-86f2-a4f0225ca8b2

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_ff.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AnisotropicColumnSums
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Theorems.hex_17.hex_4b.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_herm_lsum
import Theorems.hex_a7.hex_22.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_inWb_sum
import Theorems.hex_79.hex_e5.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_herm_comb
import Theorems.hex_94.hex_fd.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_complete0
import Theorems.hex_b1.hex_67.Thm_Formalism_FourierDecayAlt_P_HermitianFormSums_hzz
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_ef.Thm_Formalism_FourierDecayAlt_P_Qx8_frame_exists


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
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.Qr.FrameExists2 := by
  intro n r z e hz hT he hez hee
  obtain ⟨C, hC⟩ := Qx8.frame_exists hz hT
  have hexp := HermitianFormSums.complete0 hz (HermitianFormSums.hzz hT) hC he hez
  set ε : Fin (n + 1) → ℂ := fun a => herm (Hpk (n + 1) r) e (C a) with hε
  have hnorm : ∑ a, ε a * star (ε a) = 1 := by
    rw [← HermitianFormSums.herm_comb hC ε ε, ← hexp, hee]
  let εE : EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 ε
  have hin : ∀ x y : EuclideanSpace ℂ (Fin (n + 1)), inner ℂ x y = ∑ a, y a * star (x a) := by
    intro x y
    rw [PiLp.inner_apply]
    rfl
  have hεn : ‖εE‖ = 1 := by
    have h1 : inner ℂ εE εE = (1 : ℂ) := by rw [hin]; exact hnorm
    have h2 : ‖εE‖ ^ 2 = 1 := by rw [@norm_sq_eq_re_inner ℂ, h1]; simp
    nlinarith [norm_nonneg εE, sq_nonneg (‖εE‖ - 1), sq_nonneg (‖εE‖ + 1)]
  have hon : Orthonormal ℂ (({Fin.last n} : Set (Fin (n + 1))).domRestrict fun _ => εE) := by
    refine ⟨fun _ => hεn, fun i j hij => ?_⟩
    exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hbl : b (Fin.last n) = εE := hb _ rfl
  refine ⟨fun j => ∑ a, (b j.castSucc) a • C a, fun j => HermitianFormSums.inWb_sum _ _ _ hC.1, fun i j => ?_, fun j v hv => ?_⟩
  · rw [HermitianFormSums.herm_comb hC, ← hin, orthonormal_iff_ite.1 b.orthonormal]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'
      exact h (Fin.castSucc_injective _ h').symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · rw [HermitianFormSums.herm_lsum]
      apply Finset.sum_eq_zero
      intro a _
      rw [hC.2.2 a v (by simp), mul_zero]
    · rw [hexp, HermitianFormSums.herm_comb hC]
      have h1 : ∑ a, (b j.castSucc) a * star (ε a) = inner ℂ (b (Fin.last n)) (b j.castSucc) := by
        rw [hin, hbl]
      rw [show (∑ a, (b j.castSucc) a * star (herm (Hpk (n + 1) r) v (C a))) = ∑ a, (b j.castSucc) a * star (ε a) from rfl,
        h1, orthonormal_iff_ite.1 b.orthonormal, if_neg]
      exact (Fin.castSucc_lt_last j).ne'
end Formalism.FourierDecayAlt.P
