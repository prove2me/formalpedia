-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_upper_5437ede51265
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:40:24.615158+00:00
-- url     : https://prove2.me/submissions/ab89eff1-0adb-445e-ace7-3fd64f2256ff

import Mathlib
import Definitions.hex_bc.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PProjectionBounds
import Definitions.hex_b7.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStF
import Definitions.hex_f5.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiSandwichUpper
import Theorems.hex_22.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSandwich_quad_upper_pull_82b313356d0d
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_63.hex_78.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_form_le_pnorm_3117bce4796a
import Theorems.hex_b2.hex_05.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjectionBounds_pnorm_nonneg_cb2fb0f445d3
import Theorems.hex_ae.hex_20.Thm_P2M_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_bNormSq_nonneg__a0daa7565655
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
import Theorems.hex_6b.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_IsProjFrame_isRatProjFrame
import Theorems.hex_24.hex_20.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_IsSecBasis_card_eq
import Theorems.hex_ee.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_aeval_map_intQ
import Theorems.hex_8e.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_choose_bound
import Theorems.hex_09.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_exists_indep_sections
import Theorems.hex_43.hex_28.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_finrank_sec_le
import Theorems.hex_39.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isHermitian_sq_smul
import Theorems.hex_b0.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_le_of_injective_mulVec
import Theorems.hex_76.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_log_sqrt_bound
import Theorems.hex_1a.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_monoDiag_posDef
import Theorems.hex_96.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_neg_log_det_monoDiag
import Theorems.hex_ae.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_psd_sub_of_quad_le
import Theorems.hex_11.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_secTrace_mem
import Theorems.hex_6b.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_traceMat_injective
import Theorems.hex_95.hex_59.Thm_ReciprocityTheory_GeometryOfNumbersTheory_bNormSq_eq_re
import Theorems.hex_aa.hex_d9.Thm_ReciprocityTheory_GeometryOfNumbersTheory_monoNormSq_le_one
import Theorems.hex_58.hex_d3.Thm_ReciprocityTheory_GeometryOfNumbersTheory_neg_log_det_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiSandwich
open MvPolynomial MeasureTheory Module ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
  GroundTheory.Heights₂.Heights.HilbertSamuel.ProjectionBounds
open scoped ComplexOrder Matrix
noncomputable section
variable {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] {D : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiSandwich
theorem _root_.solution {x : Ix κ → Ω} {m : ConeMetric ℂ (Ix κ)} {μ : Measure (Ix κ → ℂ)}
    {e : Fin (D + 1) → Ix κ} (hfr : IsProjFrame x e) (hFS : IsPullFS x e m)
    (hint : ∀ (n r : ℕ) (b : Fin r → MvPolynomial (Ix κ) ℚ), IsSecBasis x n b → ∀ i j,
      Integrable (fun z => starRingEnd ℂ (secFun (b i) z) * secFun (b j) z * (wgt m n z : ℂ)) μ)
    (hpd : ∀ (n r : ℕ) (b : Fin r → MvPolynomial (Ix κ) ℚ), IsSecBasis x n b →
      (bGram μ (fun k => secFun (b k)) (wgt m n)).PosDef)
    (hsup : ∃ K : ℝ, ∀ (n r : ℕ) (b : Fin r → MvPolynomial (Ix κ) ℚ), 1 ≤ n → IsSecBasis x n b →
      ∀ (c : Fin r → ℂ), ∀ z ∈ pts (coordIdeal ℤ x),
        ‖∑ k, c k * secFun (b k) z‖ ^ 2 * wgt m n z ≤
          K * (n : ℝ) ^ D * bNormSq μ (fun k => secFun (b k)) (wgt m n) c) :
    ∃ (k : ℕ) (C : ℝ), ∀ n : ℕ, 1 ≤ n → ∀ (r : ℕ) (b : Fin r → MvPolynomial (Ix κ) ℚ), IsSecBasis x n b →
      -(1 / 2) * Real.log (bGram μ (fun j => secFun (b j)) (wgt m n)).det.re ≤
        (projDeg x e : ℝ) * chiP D (n + k) + C * (n : ℝ) ^ D * Real.log (n + 1) := by
  classical
  have hrat := hfr.isRatProjFrame
  obtain ⟨k, ε, hε, hli⟩ := exists_indep_sections x e hrat
  have hεH : ∀ l, ∃ Hl : MvPolynomial (Ix κ) ℤ, Hl.IsHomogeneous k ∧ aeval x Hl = ε l := fun l => by
    obtain ⟨p, hp, hpe⟩ := Submodule.mem_map.mp (hε l)
    exact ⟨p, (mem_homogeneousSubmodule _ _).mp hp, hpe⟩
  choose H hHh hHe using hεH
  have hHe' : (fun l => aeval x (H l)) = ε := funext hHe
  have hCl : ∀ l, ∃ S : ℝ, 0 ≤ S ∧ ∀ z ∈ pts (coordIdeal ℤ x),
      ‖eval z (map (Int.castRingHom ℂ) (H l))‖ ≤ S * pnorm e z ^ k :=
    fun l => form_le_pnorm hfr k _ ((hHh l).map _)
  choose Cl _ hCl using hCl
  set Cε := ∑ l, |Cl l| with hCεdef
  have hCε : ∀ l, ∀ z ∈ pts (coordIdeal ℤ x),
      ‖eval z (map (Int.castRingHom ℂ) (H l))‖ ≤ Cε * m.ρ z ^ k := fun l z hz => by
    have hmz : m.ρ z = pnorm e z := hFS z hz
    rw [hmz]
    exact (hCl l z hz).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |Cl i|) (fun i _ => abs_nonneg _) (Finset.mem_univ l)))
      (pow_nonneg (pnorm_nonneg e z) _))
  obtain ⟨K, hK⟩ := hsup
  obtain ⟨k', hk'⟩ := finrank_sec_le x e hfr
  set T : ℝ := max 1 ((projDeg x e : ℝ) ^ 3 * Cε ^ 2 * |K|) with hTdef
  have hT1 : 1 ≤ T := le_max_left _ _
  refine ⟨k, (projDeg x e : ℝ) * ((1 + k' + D : ℕ) : ℝ) ^ D * ((1 / 2) * (Real.log T / Real.log 2 + D)),
    fun n hn r b hb => ?_⟩
  obtain rfl := hb.card_eq
  choose F hFh hFb using hb.1
  have hbF : ∀ j, aeval x (b j) = aeval x (F j) := fun j => by rw [hFb j, aeval_map_intQ]
  have hgex : ∀ j l, ∃ p : MvPolynomial (Fin (D + 1)) ℤ, p.IsHomogeneous (n + k) ∧
      aeval (x ∘ e) p = secTrace x e (n + k) (aeval x (b j) * aeval x (H l)) := fun j l => by
    have hmem : aeval x (b j) * aeval x (H l) ∈ sec ℤ x (n + k) := by
      rw [hbF j, ← map_mul]
      exact Submodule.mem_map.mpr ⟨F j * H l, (mem_homogeneousSubmodule _ _).mpr ((hFh j).mul (hHh l)), rfl⟩
    obtain ⟨p, hp, hpe⟩ := Submodule.mem_map.mp (secTrace_mem x e hfr (n + k) hmem)
    exact ⟨p, (mem_homogeneousSubmodule _ _).mp hp, hpe⟩
  choose g hgh hgv using hgex
  have hinj := traceMat_injective hrat hb H hHh (by rw [hHe']; exact hli) g hgh hgv
  have hr := le_of_injective_mulVec _ hinj
  have hG' := hpd n _ b hb
  have hG := monoDiag_posDef D (n + k) (projDeg x e)
  set A := Real.sqrt (T * (n : ℝ) ^ D) with hAdef
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hTn : 1 ≤ T * (n : ℝ) ^ D := one_le_mul_of_one_le_of_one_le hT1 (one_le_pow₀ hn1)
  have hA : 0 < A := Real.sqrt_pos.mpr (by linarith)
  have hA2 : A ^ 2 = T * (n : ℝ) ^ D := Real.sq_sqrt (by linarith)
  have hnorm : (((A : ℂ) ^ 2) • bGram μ (fun j => secFun (b j)) (wgt m n) -
      ((traceMat D (n + k) g).map (Int.cast : ℤ → ℂ))ᴴ * monoDiag D (n + k) (projDeg x e) *
        (traceMat D (n + k) g).map (Int.cast : ℤ → ℂ)).PosSemidef := by
    refine psd_sub_of_quad_le (isHermitian_sq_smul hG'.isHermitian A)
      (Matrix.isHermitian_conjTranspose_mul_mul _ hG.isHermitian) fun c => ?_
    have hq := quad_upper_pull hfr hFS hb H hHh g hgh hgv hCε (mul_nonneg (abs_nonneg K)
      (pow_nonneg (Nat.cast_nonneg n) D)) (fun c z hz => (hK n _ b hn hb c z hz).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self K)
          (pow_nonneg (Nat.cast_nonneg n) D)) (bNormSq_nonneg' μ m _ c))) c
    have hβ0 := bNormSq_nonneg' μ m (n := n) (fun j => secFun (b j)) c
    have hre : (star c ⬝ᵥ (((A : ℂ) ^ 2) • bGram μ (fun j => secFun (b j)) (wgt m n)) *ᵥ c).re =
        A ^ 2 * bNormSq μ (fun j => secFun (b j)) (wgt m n) c := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
        bNormSq_eq_re μ _ _ (hint n _ b hb)]
    rw [hre, hA2]
    refine hq.trans (mul_le_mul_of_nonneg_right ?_ hβ0)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (Nat.cast_nonneg n) D)
  have hsmall : ∀ i, ((((1 : Matrix (Fin (projDeg x e * (Finset.Nat.antidiagonalTuple (D + 1) (n + k)).card))
      (Fin (projDeg x e * (Finset.Nat.antidiagonalTuple (D + 1) (n + k)).card)) ℤ).map (Int.cast : ℤ → ℂ))ᴴ *
      monoDiag D (n + k) (projDeg x e) *
      (1 : Matrix (Fin (projDeg x e * (Finset.Nat.antidiagonalTuple (D + 1) (n + k)).card))
      (Fin (projDeg x e * (Finset.Nat.antidiagonalTuple (D + 1) (n + k)).card)) ℤ).map (Int.cast : ℤ → ℂ)) i i).re
      ≤ (1 : ℝ) ^ 2 := by
    intro i
    rw [Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one, monoDiag, Matrix.diagonal_apply_eq, Complex.ofReal_re, one_pow]
    exact monoNormSq_le_one _
  have key := neg_log_det_le hr hG' hG _ hinj 1 (by simp) hA one_pos hnorm hsmall
  rw [Real.log_one, mul_zero, add_zero, neg_log_det_monoDiag] at key
  obtain ⟨hL0, hL⟩ := log_sqrt_bound D hT1 hn
  have hrb : ((finrank ℤ (sec ℤ x n) : ℕ) : ℝ) ≤ (projDeg x e : ℝ) * ((1 + k' + D : ℕ) : ℝ) ^ D * (n : ℝ) ^ D := by
    have h1 : ((finrank ℤ (sec ℤ x n) : ℕ) : ℝ) ≤ (projDeg x e : ℝ) * (((n + k' + D).choose D : ℕ) : ℝ) := by
      exact_mod_cast hk' n
    rw [mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left (choose_bound k' D hn) (Nat.cast_nonneg _))
  have hX : 0 ≤ (projDeg x e : ℝ) * ((1 + k' + D : ℕ) : ℝ) ^ D * (n : ℝ) ^ D := by positivity
  have h3 : ((finrank ℤ (sec ℤ x n) : ℕ) : ℝ) * Real.log A ≤ (projDeg x e : ℝ) * ((1 + k' + D : ℕ) : ℝ) ^ D * (n : ℝ) ^ D *
      ((1 / 2) * (Real.log T / Real.log 2 + D) * Real.log (n + 1)) :=
    (mul_le_mul_of_nonneg_right hrb hL0).trans (mul_le_mul_of_nonneg_left hL hX)
  have h4 : (projDeg x e : ℝ) * ((1 + k' + D : ℕ) : ℝ) ^ D * (n : ℝ) ^ D *
      ((1 / 2) * (Real.log T / Real.log 2 + D) * Real.log (n + 1)) =
      (projDeg x e : ℝ) * ((1 + k' + D : ℕ) : ℝ) ^ D * ((1 / 2) * (Real.log T / Real.log 2 + D)) *
        (n : ℝ) ^ D * Real.log (n + 1) := by ring
  linarith
end GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiSandwich
