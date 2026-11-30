-- Prove2me | solution 1 for Formalism.L2.Th1.D.NRDense_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:39:01.602818+00:00
-- url     : https://prove2.me/submissions/a9b1e2f8-10e4-45ee-b155-aea1e2754237

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Theorems.hex_b1.hex_da.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_isEndoZ_map
import Theorems.hex_ed.hex_64.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_endoCurve_of_endoZ
import Theorems.hex_08.hex_b4.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_cdata
import Theorems.hex_21.hex_02.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_theta_comm
import Theorems.hex_a3.hex_c4.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_curveNorm
import Theorems.hex_88.hex_a3.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_wpReg_eq
import Theorems.hex_ff.hex_a7.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_cc_mulBy
import Theorems.hex_dc.hex_8c.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_norm_natCast_eq_one
import Theorems.hex_8b.hex_0a.Thm_Formalism_ELL_FormalGroupPointsTorsion_two_le
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_a4.hex_46.Thm_Formalism_L2_Th1_A_IsDer_map_intCast
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_c7.hex_2f.Thm_Formalism_L2_Th1_A_seriesMap
import Theorems.hex_0e.hex_7c.Thm_Formalism_L2_Th1_A_shortInv
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_ad.hex_72.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_cc_mulBy
import Theorems.hex_d6.hex_e4.Thm_Formalism_L2_Th1_C_USideA_cc_mulBy
import Theorems.hex_e2.hex_a9.Thm_Formalism_L2_Th1_C_USideB_cc_mulBy
import Theorems.hex_60.hex_30.Thm_Formalism_L2_Th1_D_BrC_norm_two
import Theorems.hex_a4.hex_a0.Thm_Formalism_L2_Th1_D_EAux_cc_theta
import Theorems.hex_13.hex_f0.Thm_Formalism_L2_Th1_D_EAux_norm_two
import Theorems.hex_8a.hex_d3.Thm_Formalism_L2_Th1_D_OrbitCoverLemmas_norm_two
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_60.hex_7a.Thm_Formalism_L2_Th1_D_phCompare
import Theorems.hex_cb.hex_73.Thm_Formalism_L2_Th1_D_sigmaIsom
import Theorems.hex_df.hex_7f.Thm_Formalism_L2_Th1_D_transportNorm
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_58.hex_e2.Thm_Formalism_L2_Th1_F_hasCMByScale
import Theorems.hex_87.hex_2b.Thm_Formalism_L2_Th1_F_pOfLattice
import Theorems.hex_43.hex_73.Thm_Formalism_L2_Th1_F_seriesMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
open Formalism.L2.Th1.A (shortW logSer expSer wpReg xS xPlus)
open Formalism.L2.Th1.C (HasSecondLogDeriv wpShift IsEndoZ IsEndoCurve wTr)
namespace Formalism.L2.Th1.D
theorem _root_.solution (hSq : SqrtKur) : NRDense := by
  intro hCM4 dK L hsq hmod hCM l _ h5 hld hin ι g2 g3 ε s2 hGood hε hθ c hc hg2 hg3 hs2 σ hU m n hN
    α hα
  have hl : 2 ≤ l := hU.1.two_le
  have h2 : ‖(2 : MaximalUnramifiedExtension l)‖ = 1 := EAux.norm_two hU.1 hU.2.1 hU.2.2.1
  have hCM' := Formalism.L2.Th1.F.hasCMByScale dK L c hc hCM
  generalize Formalism.L2.Th1.F.scalePair L c hc = L' at hg2 hg3 hs2 hCM'
  have hN0 : normInt dK m n ≠ 0 := by
    intro h
    apply hN
    rw [h]
    exact dvd_zero _
  obtain ⟨S, neg, hcard, hker, hnegP, hE, hprod, hs2C⟩ := CurveNormEndomorphisms.cdata L' hmod hCM' m n hN0
  obtain ⟨-, -, hn2, hn3, hdisc, -⟩ := hGood
  have hlN : ¬ l ∣ (S.card + 1) := by
    intro h
    apply hN
    rw [← hcard]
    exact_mod_cast h
  have hpts : ∀ P : S, ∃ x y : MaximalUnramifiedExtension l, (x : ℂ_[l]) = ι (L'.weierstrassP (P : ℂ)) ∧
      (y : ℂ_[l]) = ι (L'.derivWeierstrassP (P : ℂ)) / 2 ∧ ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 := by
    intro P
    have h := hCM4 dK L' hsq hmod hCM' l h5 hld ι 1 one_ne_zero
      (by rw [one_pow, one_mul, ← hg2]; exact g2.2) (by rw [one_pow, one_mul, ← hg3]; exact g3.2)
      (by rw [one_pow, one_mul, ← hg2]; exact hn2) (by rw [one_pow, one_mul, ← hg3]; exact hn3)
      (by simp only [one_pow, one_mul]; rw [← hg2, ← hg3]; exact hdisc)
      (P : ℂ) (S.card + 1) (Nat.succ_pos _) hlN (hker P).1 (hker P).2
    simp only [one_pow, one_mul] at h
    obtain ⟨hx, hy, hxn, hyn⟩ := h
    refine ⟨⟨_, hx⟩, ⟨_, hy⟩ / 2, rfl, ?_, hxn, ?_⟩
    · push_cast
      rfl
    · rw [norm_div, h2, div_one]
      exact hyn
  choose xP yP hxP hyP hxn hyn using hpts
  have hb2 : (shortW g2 g3).b₂ = 0 := (Formalism.L2.Th1.A.shortInv (MaximalUnramifiedExtension l) g2 g3).1
  have hEq : ∀ P, (shortW g2 g3).toAffine.Equation (xP P) (yP P) := by
    intro P
    rw [WeierstrassCurve.Affine.equation_iff]
    apply Subtype.ext
    have h := congrArg ι (L'.derivWeierstrassP_sq (P : ℂ) (hker P).2)
    simp only [map_pow, map_sub, map_mul, map_ofNat] at h
    simp only [shortW]
    push_cast
    have h4 : ((4 : MaximalUnramifiedExtension l) : ℂ_[l]) = 4 := rfl
    rw [hxP, hyP, hg2, hg3, h4]
    linear_combination h / 4
  have hneg : ∀ P, xP (neg P) = xP P ∧
      yP (neg P) = (shortW g2 g3).toAffine.negY (xP P) (yP P) := by
    intro P
    constructor
    · apply Subtype.ext
      rw [hxP, hxP, (hnegP P).1]
    · apply Subtype.ext
      simp only [WeierstrassCurve.Affine.negY, shortW]
      push_cast
      rw [hyP, hyP, (hnegP P).2, map_neg]
      ring
  have hmapE : PowerSeries.map (MaximalUnramifiedExtension l).subtype (wpReg (shortW g2 g3)) =
      PowerSeries.map (ι : ℂ →+* ℂ_[l]) (Formalism.L2.Th1.F.pSeries L') := by
    rw [CurveNormEndomorphisms.wpReg_eq, Formalism.L2.Th1.F.pOfLattice L',
      (Formalism.L2.Th1.F.seriesMap _ _ (MaximalUnramifiedExtension l).subtype g2 g3 0 0).2.2.1,
      (Formalism.L2.Th1.F.seriesMap _ _ (ι : ℂ →+* ℂ_[l]) L'.g₂ L'.g₃ 0 0).2.2.1]
    change Formalism.L2.Th1.F.pOf (g2 : ℂ_[l]) (g3 : ℂ_[l]) = Formalism.L2.Th1.F.pOf (ι L'.g₂) (ι L'.g₃)
    rw [hg2, hg3]
  have hZ : IsEndoZ (PowerSeries.map (MaximalUnramifiedExtension l).subtype (wpReg (shortW g2 g3))) neg
      (fun P => (MaximalUnramifiedExtension l).subtype (xP P + (shortW g2 g3).b₂ / 12))
      (fun P : S => PowerSeries.map (ι : ℂ →+* ℂ_[l])
        (Formalism.L2.Th1.F.taylor0 (fun z => L'.weierstrassP (z + (P : ℂ)))))
      ((MaximalUnramifiedExtension l).subtype α) := by
    have h := CurveNormEndomorphisms.isEndoZ_map (ι : ℂ →+* ℂ_[l]) hE
    have e1 : (fun P => (MaximalUnramifiedExtension l).subtype (xP P + (shortW g2 g3).b₂ / 12)) =
        fun P : S => (ι : ℂ →+* ℂ_[l]) (L'.weierstrassP (P : ℂ)) := by
      funext P
      rw [hb2, zero_div, add_zero]
      exact hxP P
    have e2 : (MaximalUnramifiedExtension l).subtype α = (ι : ℂ →+* ℂ_[l]) ((m : ℂ) + (n : ℂ) * omegaK dK) := hα
    rw [hmapE, e1, e2]
    exact h
  have hEC := CurveNormEndomorphisms.endoCurve_of_endoZ (MaximalUnramifiedExtension l).subtype (shortW g2 g3) hEq hneg hZ
  obtain ⟨hw, hσw⟩ := hSq dK hsq hmod l h5 hin ι
  obtain ⟨w, hwc⟩ : ∃ w : MaximalUnramifiedExtension l, (w : ℂ_[l]) = ι (omegaK dK) := ⟨⟨_, hw⟩, rfl⟩
  have hσ : σ w = 1 - w := hσw σ hU w hwc
  have hαw : α = (m : MaximalUnramifiedExtension l) + (n : MaximalUnramifiedExtension l) * w := by
    apply Subtype.ext
    push_cast
    rw [hα, hwc]
    simp
  have hσα : σ α = (m : MaximalUnramifiedExtension l) + (n : MaximalUnramifiedExtension l) * (1 - w) := by
    rw [hαw]
    simp [hσ]
  have hσσ : σ (σ α) = α := by
    rw [hσα, hαw]
    simp [hσ]
  have hNK : α * σ α = (Fintype.card S : MaximalUnramifiedExtension l) + 1 := by
    apply Subtype.ext
    have h := congrArg ι hprod
    simp only [map_mul, map_add, map_sub, map_intCast, map_natCast, map_one] at h
    rw [hσα, hαw, Fintype.card_coe]
    push_cast
    rw [hwc]
    exact h
  have hal : ‖α‖ = 1 := by
    have h1 : ‖α * σ α‖ = 1 := by
      rw [hNK, Fintype.card_coe]
      have := CurveNormEndomorphisms.norm_natCast_eq_one (K := MaximalUnramifiedExtension l) hU.1 hU.2.2.1 hlN
      push_cast at this
      exact this
    rw [norm_mul, sigmaIsom (MaximalUnramifiedExtension l) l σ hU α] at h1
    exact (mul_self_eq_one_iff.mp h1).resolve_right (by have := norm_nonneg α; linarith)
  have hs : α * (α - σ α) * s2 = ∑ P, xP P := by
    apply Subtype.ext
    have h := congrArg ι hs2C
    simp only [map_mul, map_add, map_sub, map_intCast, map_one, map_sum] at h
    rw [hσα, hαw]
    push_cast
    rw [hwc, hs2, h]
    exact Finset.sum_congr rfl (fun P _ => (hxP P).symm)
  have hsim := CurveNormEndomorphisms.curveNorm h2 s2 hn2 hn3 hEC hxn hyn hNK hal hs
  exact transportNorm (MaximalUnramifiedExtension l) l σ hU (thetaS l g2 g3 ε) (phCurve g2 g3 s2) (phFF l g2 g3 s2 ε)
    _ α (EAux.cc_theta hl g2 g3 ε) hθ (CurveNormEndomorphisms.cc_mulBy g2 g3 α) hal.le hσσ
    (CurveNormEndomorphisms.theta_comm hl g2 g3 ε α) hsim (phCompare (MaximalUnramifiedExtension l) l hU.1 g2 g3 s2 ε hε hθ)
end Formalism.L2.Th1.D
