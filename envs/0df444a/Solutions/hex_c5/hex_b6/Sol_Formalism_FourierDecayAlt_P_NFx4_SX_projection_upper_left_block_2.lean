-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.SX.projection_upper_left_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:07:20.212726+00:00
-- url     : https://prove2.me/submissions/54239faf-0ae2-42ac-a5aa-6b8b459ed2d7

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_79.hex_87.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kap_Pj
import Theorems.hex_4a.hex_a5.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_Pj_idem
import Theorems.hex_03.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Pj_idem
import Theorems.hex_32.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kap_Pj
import Theorems.hex_c9.hex_26.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kappa_commute_lowering_data
import Theorems.hex_09.hex_0f.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kappa_commute_raising_data
import Theorems.hex_6c.hex_44.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_normal_form_upper_left
import Theorems.hex_28.hex_c9.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_comm_Pj
import Theorems.hex_bb.hex_85.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kc_GG
import Theorems.hex_e7.hex_95.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kc_GGi
import Theorems.hex_43.hex_25.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_projection_lower_sum_zero
import Theorems.hex_2b.hex_8e.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Pj_kZ
import Theorems.hex_26.hex_9e.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_projection_upper_sum_zero
import Theorems.hex_6e.hex_49.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_projection_quartic_zero
import Theorems.hex_53.hex_08.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kappa_commute_gamma_product
import Theorems.hex_c4.hex_6a.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_diagonal_upper_lowering_factor
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (v : ℂ) (ρ : M.Ty P) :
    Pj d.κ ρ * d.QQ v 0 0 * Pj d.κ ρ = M.wC P ρ v • (d.L.GGi * Pj d.κ ρ) +
      M.xC P ρ v • (d.L.GG * d.L.m0 v * d.L.l0 v * Pj d.κ ρ) := by
  rw [normal_form_upper_left]
  simp only [mul_add, add_mul]
  have z1 : Pj d.κ ρ * (d.L.GG * d.L.m0 v * d.L.GGi * d.weightedSumBis v) * Pj d.κ ρ = 0 := by
    rw [show Pj d.κ ρ * (d.L.GG * d.L.m0 v * d.L.GGi * d.weightedSumBis v) * Pj d.κ ρ =
      (Pj d.κ ρ * (d.L.GG * d.L.m0 v * d.L.GGi)) * d.weightedSumBis v * Pj d.κ ρ by simp only [mul_assoc],
      comm_Pj hd (fun f => ((kc_GG hd f).mul_right (kappa_commute_raising_data hd f v)).mul_right (kc_GGi hd f)),
      show d.L.GG * d.L.m0 v * d.L.GGi * Pj d.κ ρ * d.weightedSumBis v * Pj d.κ ρ =
        d.L.GG * d.L.m0 v * d.L.GGi * (Pj d.κ ρ * d.weightedSumBis v * Pj d.κ ρ) by simp only [mul_assoc], projection_lower_sum_zero hd, mul_zero]
  have z2 : Pj d.κ ρ * (d.S12 v * d.L.l0 v) * Pj d.κ ρ = 0 := by
    rw [show Pj d.κ ρ * (d.S12 v * d.L.l0 v) * Pj d.κ ρ = Pj d.κ ρ * d.S12 v * (d.L.l0 v * Pj d.κ ρ) by
      simp only [mul_assoc], ← comm_Pj hd (kappa_commute_lowering_data hd · v), ← mul_assoc, projection_upper_sum_zero hd, zero_mul]
  have z3 : Pj d.κ ρ * (d.L.GGi * d.S4 v) * Pj d.κ ρ = 0 := by
    rw [← mul_assoc, comm_Pj hd (kc_GGi hd), mul_assoc, mul_assoc, ← mul_assoc (Pj d.κ ρ), projection_quartic_zero hd, mul_zero]
  rw [z1, z2, z3, add_zero, add_zero, add_zero]
  congr 1
  · rw [show Pj d.κ ρ * (d.L.GGi * d.κ (fun ρ => M.wC P ρ v)) * Pj d.κ ρ =
      (Pj d.κ ρ * d.L.GGi) * (d.κ (fun ρ => M.wC P ρ v) * Pj d.κ ρ) by simp only [mul_assoc], kap_Pj,
      comm_Pj hd (kc_GGi hd), mul_smul_comm, mul_assoc, Pj_idem]
  · rw [diagonal_upper_lowering_factor hd, Q.NFData.x, Pj_kZ hd (kappa_commute_gamma_product hd · v)]
end Formalism.FourierDecayAlt.P.NFx4.SX
