-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.ssDown
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:20:39.255669+00:00
-- url     : https://prove2.me/submissions/de34836b-59cc-472c-bb53-7a9697b53da7

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_79.hex_87.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kap_Pj
import Theorems.hex_4a.hex_a5.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_Pj_idem
import Theorems.hex_9c.hex_0f.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_normal_form_lower_left
import Theorems.hex_31.hex_98.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_normal_form_upper_right
import Theorems.hex_9c.hex_c5.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_normal_form_diagonal
import Theorems.hex_49.hex_bc.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_up_of_off
import Theorems.hex_03.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Pj_idem
import Theorems.hex_32.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kap_Pj
import Theorems.hex_02.hex_39.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_neg
import Theorems.hex_17.hex_11.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_supp_SSs
import Theorems.hex_8b.hex_91.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_left_none
import Theorems.hex_b0.hex_21.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_ext_right
import Theorems.hex_2b.hex_0b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_normal_form_upper_right
import Theorems.hex_54.hex_3b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_normal_form_lower_left
import Theorems.hex_9a.hex_78.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_normal_form_diagonal
import Theorems.hex_99.hex_9b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_lower_determinant_relation
import Theorems.hex_8f.hex_13.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_blk_21_12
import Theorems.hex_a4.hex_05.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_up_inj
import Theorems.hex_07.hex_83.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_xC_root
import Theorems.hex_33.hex_09.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_rho_up
import Theorems.hex_66.hex_6d.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_xEx_below
import Theorems.hex_fb.hex_3b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_xEx_below_zero
import Theorems.hex_28.hex_c9.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_comm_Pj
import Theorems.hex_15.hex_4b.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_kappa_commute_upper_diagonal
import Theorems.hex_31.hex_72.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Pj_GGx
import Theorems.hex_43.hex_25.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_projection_lower_sum_zero
import Theorems.hex_6e.hex_8b.Thm_Formalism_FourierDecayAlt_P_Mx4_up_inj
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_aa.hex_5a.Thm_Formalism_FourierDecayAlt_P_Mx6_rho_up
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_04.hex_e5.Thm_Formalism_FourierDecayAlt_P_Mx7_rho_up
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_8a.hex_8d.Thm_Formalism_FourierDecayAlt_P_nrmFacts_statement
import Theorems.hex_3d.hex_b8.Thm_Formalism_FourierDecayAlt_P_realPoints_statement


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
theorem _root_.solution (hP : P.OK) (hS : Wd.IsStart d.QQ (M.qC P)) {l : ℕ} (hl : l ∈ Icc 1 (P.k - 1)) :
    d.SS l * star (d.SS l) = d.κ fun ρ => ((M.NrmDown P l ρ : ℝ) : ℂ) := by
  refine ext_right hd fun ρ => ?_
  rw [kap_Pj]
  have hNF := Formalism.FourierDecayAlt.P.nrmFacts_statement P hP l hl
  by_cases h : ∃ τ, M.Up P l τ ρ
  · obtain ⟨τ, hτ⟩ := h
    obtain ⟨Y, hY⟩ : ∃ Y : ℂ, Y = -(M.rho P ρ l : ℂ) := ⟨_, rfl⟩
    have hx0 : M.xC P ρ Y = 0 := by rw [hY]; exact xC_root ρ hl

    have e1 := congrArg (fun X => Pj d.κ ρ * X * Pj d.κ ρ) (lower_determinant_relation d hS Y)
    rw [mul_sub, sub_mul, show Pj d.κ ρ * (d.QQ Y 1 1 * d.QQ (Y + 1) 0 0) = Pj d.κ ρ * d.QQ Y 1 1 * d.QQ (Y + 1) 0 0
      by rw [mul_assoc], normal_form_diagonal, Pj_GGx hd, hx0, zero_smul, zero_mul, zero_mul, sub_zero] at e1
    rw [show Pj d.κ ρ * -algebraMap ℂ A (M.qC P Y) * Pj d.κ ρ = -(M.qC P Y • Pj d.κ ρ) by
      rw [mul_neg, neg_mul, ← Algebra.commutes, mul_assoc, Pj_idem, ← Algebra.smul_def]] at e1
    rw [normal_form_lower_left, normal_form_upper_right] at e1
    simp only [add_mul, mul_add] at e1
    have z1 : Pj d.κ ρ * (d.L.GG * d.x Y * d.L.l0 Y * (d.L.GG * d.x (Y + 1) * d.L.m0 (Y + 1))) * Pj d.κ ρ = 0 := by
      rw [show d.L.GG * d.x Y * d.L.l0 Y * (d.L.GG * d.x (Y + 1) * d.L.m0 (Y + 1)) =
        d.L.GG * d.x Y * (d.L.l0 Y * (d.L.GG * d.x (Y + 1) * d.L.m0 (Y + 1))) by simp only [mul_assoc], ← mul_assoc,
        Pj_GGx hd, hx0]; simp
    have z2 : Pj d.κ ρ * (d.L.GG * d.x Y * d.L.l0 Y * d.S12 (Y + 1)) * Pj d.κ ρ = 0 := by
      rw [show d.L.GG * d.x Y * d.L.l0 Y * d.S12 (Y + 1) =
        d.L.GG * d.x Y * (d.L.l0 Y * d.S12 (Y + 1)) by simp only [mul_assoc], ← mul_assoc,
        Pj_GGx hd, hx0]; simp
    have z3 : Pj d.κ ρ * (d.weightedSumBis Y * (d.L.GG * d.x (Y + 1) * d.L.m0 (Y + 1))) * Pj d.κ ρ = 0 := by
      rw [show Pj d.κ ρ * (d.weightedSumBis Y * (d.L.GG * d.x (Y + 1) * d.L.m0 (Y + 1))) * Pj d.κ ρ =
        Pj d.κ ρ * d.weightedSumBis Y * ((d.L.GG * d.x (Y + 1) * d.L.m0 (Y + 1)) * Pj d.κ ρ) by simp only [mul_assoc],
        ← comm_Pj hd (kappa_commute_upper_diagonal hd · (Y + 1)) ρ, ← mul_assoc, projection_lower_sum_zero hd, zero_mul]
    rw [z1, z2, z3, zero_add, zero_add, zero_add, blk_21_12 hd, Finset.sum_eq_single l] at e1
    · rw [dif_pos ⟨τ, hτ⟩] at e1
      have hc := (⟨τ, hτ⟩ : ∃ τ, M.Up P l τ ρ).choose_spec
      have hτ' : (⟨τ, hτ⟩ : ∃ τ, M.Up P l τ ρ).choose = τ := up_inj hc hτ
      rw [hτ', xEx_below hτ, xEx_below hτ] at e1
      obtain ⟨hpos, hND⟩ := (hNF τ).1 ρ hτ
      set D1 : ℝ := ∏ i ∈ (Icc 1 (P.k - 1)).erase l, (M.rho P ρ i - M.rho P ρ l) with hD1
      set D2 : ℝ := ∏ i ∈ (Icc 1 (P.k - 1)).erase l, (M.rho P ρ i - M.rho P ρ l + 1) with hD2
      have hN : M.Nrm P l τ = -I.qpoly P.k P.T P.T' P.u P.u' (-M.rho P ρ l) / (D2 * D1) := by
        unfold M.Nrm
        have e3 : M.rho P τ l = M.rho P ρ l - 1 := by rw [rho_up hτ hl, if_pos rfl]; ring
        rw [e3, hD1, hD2, show -(M.rho P ρ l - 1) - 1 = -M.rho P ρ l by ring]
        congr 2
        · refine Finset.prod_congr rfl fun i hi => ?_
          rw [Finset.mem_erase] at hi; rw [rho_up hτ hi.2, if_neg hi.1]; ring
        · refine Finset.prod_congr rfl fun i hi => ?_
          rw [Finset.mem_erase] at hi; rw [rho_up hτ hi.2, if_neg hi.1]; ring
      have hDne : D2 * D1 ≠ 0 := by
        intro h0; rw [hN, h0, div_zero] at hpos; exact lt_irrefl _ hpos
      have hq : M.qC P Y = (I.qpoly P.k P.T P.T' P.u P.u' (-M.rho P ρ l) : ℂ) := by
        rw [hY, ← (Formalism.FourierDecayAlt.P.realPoints_statement P ρ (-M.rho P ρ l)).2]; push_cast; ring_nf
      have hc1 : (∏ i ∈ (Icc 1 (P.k - 1)).erase l, (Y + (M.rho P ρ i : ℂ))) = (D1 : ℂ) := by
        rw [hD1]; push_cast; refine Finset.prod_congr rfl fun i _ => ?_; rw [hY]; ring
      have hc2 : (∏ i ∈ (Icc 1 (P.k - 1)).erase l, (Y + 1 + (M.rho P ρ i : ℂ))) = (D2 : ℂ) := by
        rw [hD2]; push_cast; refine Finset.prod_congr rfl fun i _ => ?_; rw [hY]; ring
      rw [hc1, hc2, hq] at e1
      have hcne : ((D1 : ℂ) * (D2 : ℂ)) ≠ 0 := by
        rw [mul_comm]; exact_mod_cast hDne
      have e4 : ((M.NrmDown P l ρ : ℝ) : ℂ) = -(I.qpoly P.k P.T P.T' P.u P.u' (-M.rho P ρ l) : ℂ) / ((D1 : ℂ) * (D2 : ℂ)) := by
        rw [hND, hN]; push_cast; rw [mul_comm (D2 : ℂ)]
      have e5 : d.SS l * star (d.SS l) * Pj d.κ ρ =
          ((D1 : ℂ) * (D2 : ℂ))⁻¹ • (((D1 : ℂ) * (D2 : ℂ)) • (d.SS l * star (d.SS l) * Pj d.κ ρ)) := by
        rw [smul_smul, inv_mul_cancel₀ hcne, one_smul]
      rw [e4, e5, e1, smul_neg, smul_smul, ← neg_smul]
      congr 1; ring
    · intro m hm hml
      split_ifs with h'
      · rw [hY, xEx_below_zero hl (Ne.symm hml) h'.choose_spec]; simp
      · simp
    · intro h'; exact absurd hl h'
  · have hs : star (d.SS l) * Pj d.κ ρ = 0 := left_none hd (supp_SSs hd l) (fun τ hτ => h ⟨τ, by
      have := off_neg hτ; rw [neg_neg] at this; exact up_of_off this⟩)
    rw [mul_assoc, hs, mul_zero, (hNF ρ).2.2 h]; simp
end Formalism.FourierDecayAlt.P.NFx4.SX
