-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.nFOrder0OfParts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:07:19.394416+00:00
-- url     : https://prove2.me/submissions/3959cc3c-f796-4647-9c78-057dc8b39290

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_6a.hex_10.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_rho_ne
import Theorems.hex_96.hex_1b.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_dZ_smooth
import Theorems.hex_4a.hex_f7.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_dZb_smooth
import Theorems.hex_97.hex_6a.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_isOpen_U
import Theorems.hex_e8.hex_70.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_fst_mul
import Theorems.hex_c5.hex_ef.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_fst_sub
import Theorems.hex_ea.hex_06.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_fst_neg
import Theorems.hex_48.hex_11.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_fst_one
import Theorems.hex_c6.hex_a5.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_fst_zero
import Theorems.hex_f5.hex_fc.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_fst_alg
import Theorems.hex_b0.hex_f9.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_fst_smul
import Theorems.hex_31.hex_fc.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_fst_sum
import Theorems.hex_16.hex_d3.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_fst_mkP
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk
import Theorems.hex_ce.hex_46.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_diag
import Theorems.hex_3a.hex_ce.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_sum_Pj
import Theorems.hex_1e.hex_ce.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_decomp
import Theorems.hex_1a.hex_aa.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_block_zero
import Theorems.hex_2c.hex_1b.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_star_block_zero
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4
import Theorems.hex_c5.hex_78.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B3
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_67.hex_9e.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B6
import Theorems.hex_98.hex_4a.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_diagonal_kill_of_zero
import Theorems.hex_e4.hex_dc.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_fin_nab
import Theorems.hex_20.hex_27.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_fn_comm
import Theorems.hex_fa.hex_4d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_kcomm
import Theorems.hex_c7.hex_98.Thm_Formalism_FourierDecayAlt_P_Fr5_fn_comm
import Theorems.hex_3a.hex_13.Thm_Formalism_FourierDecayAlt_P_Fr6_fn_comm
import Theorems.hex_48.hex_0b.Thm_Formalism_FourierDecayAlt_P_Mx3_rhoUp
import Theorems.hex_88.hex_ea.Thm_Formalism_FourierDecayAlt_P_Mx4_rhoUp
import Theorems.hex_d1.hex_28.Thm_Formalism_FourierDecayAlt_P_Mx5_fn_comm
import Theorems.hex_57.hex_49.Thm_Formalism_FourierDecayAlt_P_Mx7_fn_comm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution : NF.NFOrder0OfParts := by
  intro hMZ hAZ Wp Wq _ _ _ _ _ _ P z z' π π' hPl X d hL hSL hRel hQQ f hf W W₁ W₂ hW hW1 hW2
  have hU := isOpen_U P.TT
  have hf1 := dZ_smooth hU hf
  have hf2 := dZb_smooth hU hf
  have kW := kcomm hMZ hAZ hPl X d hL hQQ f hf W hW
  have kW1 := kcomm hMZ hAZ hPl X d hL hQQ _ hf1 W₁ hW1
  have kW2 := kcomm hMZ hAZ hPl X d hL hQQ _ hf2 W₂ hW2
  have hc := fun Y => hAZ Wp Wq P z z' π π' hPl X f hf W W₁ W₂ hW hW1 hW2 Y
  have e10 : ∀ Y, X.t Y 1 0 = (d.QQ Y 1 0).1 := fun Y => by rw [← hQQ Y]; rfl
  have e01 : ∀ Y, X.t Y 0 1 = (d.QQ Y 0 1).1 := fun Y => by rw [← hQQ Y]; rfl
  have e11 : ∀ Y, X.t Y 1 1 = (d.QQ Y 1 1).1 := fun Y => by rw [← hQQ Y]; rfl
  have hL' := hL
  obtain ⟨-, -, -, -, -, -, hζ, -, hζb, -, hGG, hGGi, -⟩ := hL'
  have hGiG : X.fn 5 * X.fn 4 = 1 := by
    have e : (d.L.GGi * d.L.GG).1 = (1 : Q.Pr (Q.RadSp P.k P.r z z' π π')).1 := by rw [d.L.GGi_GG]
    rw [fst_mul, hGGi, hGG, fst_mkP, fst_mkP, fst_one] at e
    exact e
  have hPW : ∀ σ, (Pj d σ).1 * W = W * (Pj d σ).1 := fun σ => (kW _).eq
  have hPW1 : ∀ σ, (Pj d σ).1 * W₁ = W₁ * (Pj d σ).1 := fun σ => (kW1 _).eq
  have hPW2 : ∀ σ, (Pj d σ).1 * W₂ = W₂ * (Pj d σ).1 := fun σ => (kW2 _).eq
  have hsum : ∑ σ, (Pj d σ).1 = 1 := by rw [← fst_sum, sum_Pj, fst_one]
  have hP := hPl.1
  refine ⟨fun g => kW g, fun l hl => ⟨?_, ?_⟩, ?_, ?_⟩
  ·
    rw [decomp d (d.SS l)]
    simp only [fst_sum]
    refine Commute.sum_left _ _ _ fun a _ => Commute.sum_left _ _ _ fun b _ => ?_
    by_cases hUp : M.Up P l b a
    · set Y : ℂ := -(M.rho P b l : ℂ) with hY
      have hx0 : M.xC P b Y = 0 := by
        unfold M.xC
        exact Finset.prod_eq_zero hl (by rw [hY]; ring)
      have hc0 : M.xEx P {l} b Y ≠ 0 := by
        unfold M.xEx
        refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
        have hi' := Finset.mem_sdiff.1 hi
        have hne : M.rho P b i ≠ M.rho P b l :=
          rho_ne P hP b hi'.1 hl (fun e => hi'.2 (by simp [e]))
        intro h0
        apply hne
        have : ((M.rho P b i : ℝ) : ℂ) = ((M.rho P b l : ℝ) : ℂ) := by rw [hY] at h0; linear_combination h0
        exact_mod_cast this
      have hE := congrArg Prod.fst (B1 hRel hl hUp Y)
      rw [fst_mul, fst_mul, ← e10, fst_smul] at hE
      have h22 := congrArg Prod.fst (diagonal_kill_of_zero (d := d) Y b hx0)
      rw [fst_mul, ← e11, fst_zero] at h22
      have hcm : X.t Y 1 0 * W = W * X.t Y 1 0 + (-W₁) * X.t Y 1 1 := by
        rw [(hc Y).1, neg_mul, ← sub_eq_add_neg]
      exact blk hc0 hE h22 hcm (hPW a) (hPW b)
    · rw [block_zero hRel hUp, fst_zero]
      exact Commute.zero_left _
  ·
    rw [decomp d (star (d.SS l))]
    simp only [fst_sum]
    refine Commute.sum_left _ _ _ fun a _ => Commute.sum_left _ _ _ fun b _ => ?_
    by_cases hUp : M.Up P l a b
    · set Y : ℂ := -(M.rho P b l : ℂ) with hY
      have hx0 : M.xC P b Y = 0 := by
        unfold M.xC
        exact Finset.prod_eq_zero hl (by rw [hY]; ring)
      have hc0 : M.xEx P {l} a Y ≠ 0 := by
        unfold M.xEx
        refine Finset.prod_ne_zero_iff.2 fun i hi => ?_
        have hi' := Finset.mem_sdiff.1 hi
        have hil : i ≠ l := fun e => hi'.2 (by simp [e])
        have hup := Mx3.rhoUp P l a b hUp i hi'.1
        rw [if_neg hil, add_zero] at hup
        have hne : M.rho P b i ≠ M.rho P b l := rho_ne P hP b hi'.1 hl hil
        intro h0
        apply hne
        have : ((M.rho P b i : ℝ) : ℂ) = ((M.rho P b l : ℝ) : ℂ) := by
          rw [hY] at h0; rw [hup]; linear_combination h0
        exact_mod_cast this
      have hE := congrArg Prod.fst (B4 hRel hl hUp Y)
      rw [fst_mul, fst_mul, ← e01, fst_smul] at hE
      have h22 := congrArg Prod.fst (diagonal_kill_of_zero (d := d) Y b hx0)
      rw [fst_mul, ← e11, fst_zero] at h22
      exact blk hc0 hE h22 (hc Y).2.2 (hPW a) (hPW b)
    · rw [star_block_zero hRel hUp, fst_zero]
      exact Commute.zero_left _
  ·
    have hxI : ∀ ρ, M.xC P ρ Complex.I ≠ 0 := by
      intro ρ
      unfold M.xC
      refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
      intro h0
      have := congrArg Complex.im h0
      simp at this
    have hZ : (algebraMap ℂ (Module.End ℂ _) (Complex.I + 1 / 2) * (d.L.ζb.1 * d.L.GGi.1)) * W =
        W * (algebraMap ℂ (Module.End ℂ _) (Complex.I + 1 / 2) * (d.L.ζb.1 * d.L.GGi.1)) := by
      rw [hζb, hGGi, fst_mkP, fst_mkP]
      exact ((Algebra.commute_algebraMap_left _ _).mul_left
        (Commute.mul_left (fn_comm X W f hW 2) (fn_comm X W f hW 5))).eq
    have key := fin_nab Finset.univ (fun ρ => (Pj d ρ).1) hsum d.L.nab.1 _ W (-W₁) hZ (fun ρ _ => by
      have hE := congrArg Prod.fst (B3 hRel Complex.I ρ)
      rw [fst_mul, fst_mul, ← e10, fst_smul, fst_mul, fst_mul] at hE
      have h22 := congrArg Prod.fst (B6 hRel Complex.I ρ)
      rw [fst_mul, fst_mul, ← e11, fst_smul, fst_mul] at h22
      have hcm : X.t Complex.I 1 0 * W = W * X.t Complex.I 1 0 + (-W₁) * X.t Complex.I 1 1 := by
        rw [(hc Complex.I).1, neg_mul, ← sub_eq_add_neg]
      have hG : d.L.GG.1 = X.fn 4 := by rw [hGG]; rfl
      have hGi : d.L.GGi.1 * d.L.GG.1 = 1 := by rw [hGG, hGGi]; exact hGiG
      have hd := diag (hxI ρ) hE h22 hcm (hPW ρ) (by rw [mul_neg, neg_mul, hPW1 ρ])
        (by rw [hG]; exact fn_comm X W f hW 4)
        (by rw [hG, mul_neg, neg_mul, fn_comm X W₁ _ hW1 4]) hGi
      have hl0 : (d.L.l0 Complex.I).1 = -d.L.nab.1 -
          algebraMap ℂ (Module.End ℂ _) (Complex.I + 1 / 2) * (d.L.ζb.1 * d.L.GGi.1) := by
        simp only [R.LevelData.l0, fst_sub, fst_neg, fst_mul, fst_alg]
      rw [hl0] at hd
      exact hd)
    rw [key, sub_neg_eq_add]
  ·
    have hxI : ∀ ρ, M.xC P ρ Complex.I ≠ 0 := by
      intro ρ
      unfold M.xC
      refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
      intro h0
      have := congrArg Complex.im h0
      simp at this
    have hZ : (algebraMap ℂ (Module.End ℂ _) (Complex.I - 1 / 2) * (d.L.ζ.1 * d.L.GGi.1)) * W =
        W * (algebraMap ℂ (Module.End ℂ _) (Complex.I - 1 / 2) * (d.L.ζ.1 * d.L.GGi.1)) := by
      rw [hζ, hGGi, fst_mkP, fst_mkP]
      exact ((Algebra.commute_algebraMap_left _ _).mul_left
        (Commute.mul_left (fn_comm X W f hW 0) (fn_comm X W f hW 5))).eq
    have key := fin_nab Finset.univ (fun ρ => (Pj d ρ).1) hsum d.L.nabs.1 _ W W₂ hZ (fun ρ _ => by
      have hE := congrArg Prod.fst (B5 hRel Complex.I ρ)
      rw [fst_mul, fst_mul, ← e01, fst_smul, fst_mul, fst_mul] at hE
      have h22 := congrArg Prod.fst (B6 hRel Complex.I ρ)
      rw [fst_mul, fst_mul, ← e11, fst_smul, fst_mul] at h22
      have hG : d.L.GG.1 = X.fn 4 := by rw [hGG]; rfl
      have hGi : d.L.GGi.1 * d.L.GG.1 = 1 := by rw [hGG, hGGi]; exact hGiG
      have hd := diag (hxI ρ) hE h22 (hc Complex.I).2.2 (hPW ρ) (hPW2 ρ)
        (by rw [hG]; exact fn_comm X W f hW 4)
        (by rw [hG]; exact fn_comm X W₂ _ hW2 4) hGi
      have hm0 : (d.L.m0 Complex.I).1 = -d.L.nabs.1 -
          algebraMap ℂ (Module.End ℂ _) (Complex.I - 1 / 2) * (d.L.ζ.1 * d.L.GGi.1) := by
        simp only [R.LevelData.m0, fst_sub, fst_neg, fst_mul, fst_alg]
      rw [hm0] at hd
      exact hd)
    exact key
end Formalism.FourierDecayAlt.P.NFx4.NO
