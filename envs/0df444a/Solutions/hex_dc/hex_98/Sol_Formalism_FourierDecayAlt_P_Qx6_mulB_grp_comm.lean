-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.mulB_grp_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:11:25.035561+00:00
-- url     : https://prove2.me/submissions/76a1ec7b-0faa-4bfe-854d-6283b3d33e6a

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_e6.hex_55.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_congr
import Theorems.hex_03.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_good_grp
import Theorems.hex_cd.hex_72.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_good_mul
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c5.hex_52.Thm_Formalism_FourierDecayAlt_P_Qx2_smooth_zero
import Theorems.hex_78.hex_fd.Thm_Formalism_FourierDecayAlt_P_Qx3_sf_slice
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_59.hex_2e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_comp
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {L : Fin (r + 1)} {Dc : (Fin r → ℂ) → Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (ho : IsOpen (UU Dc)) {α : (Fin r → ℂ) → ℂ} (hα : SmoothFam k r L (UU Dc) (fun c _ => α c))
    {T : (Mx k r → E) → Mx k r → E} (hP : Qx3.Pres L (UU Dc) T) (hLL : ∀ c ∈ OmX r, Qx2.LL k r L (Dc c) T) :
    Commute (mulB E L ho (fun c _ => α c)) ((sfData E L ho).hat (grp T)) := by
  show _ * _ = _ * _
  unfold mulB
  have g1 := sf_good_mul (E := E) ho hα
  have g2 := sf_good_grp ho hP hLL
  rw [← HatData.hat_comp g1 g2, ← HatData.hat_comp g2 g1]
  refine HatData.hat_congr (g1.comp g2) (g2.comp g1) (fun Φ hΦ => (cutP_eq_iff _ _).2 (fun c hc g hg hgD => ?_))
  show α c • T (Φ c) g = T (fun x => α c • Φ c x) g
  have hs := Qx3.sf_slice (Dc := Dc) hΦ hc
  have h0 := (hLL c hc).lin (fun _ => 0) (Φ c) (α c) Qx2.smooth_zero hs g ⟨hg, hgD⟩
  have h00 := (hLL c hc).lin (fun _ => 0) (fun _ => 0) 1 Qx2.smooth_zero Qx2.smooth_zero g ⟨hg, hgD⟩
  simp only [smul_zero, add_zero, one_smul, left_eq_add] at h00
  simp only [zero_add, h00] at h0
  exact h0.symm
end Formalism.FourierDecayAlt.P.Qx6
