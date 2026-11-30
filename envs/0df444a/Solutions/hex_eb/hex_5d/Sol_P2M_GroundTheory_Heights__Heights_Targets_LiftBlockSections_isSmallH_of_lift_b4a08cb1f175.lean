-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_isSmallH_of_lift_b4a08cb1f175
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:29:19.488369+00:00
-- url     : https://prove2.me/submissions/4f5bb9fd-bd18-477c-8eb5-80307246741d

import Mathlib
import Definitions.hex_fd.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftBlockDatum
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
import Definitions.hex_5f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_LiftBlockSections
import Theorems.hex_52.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_homog_rename_old_717f46dc57bf
import Theorems.hex_e7.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_addBlock_comp_oldEmb_d31aa6bdcf69
import Theorems.hex_3a.hex_16.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_eval_rename_old_2ce0c803d47e
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_5b.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_X_15a021df7335
import Theorems.hex_6e.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_mul_21358e050720
import Theorems.hex_f4.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_homog_pow_c944d48f862c
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_9f.hex_15.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_aeval_chartMon_95ad28bb0ead
import Theorems.hex_6a.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_eval_chartMon_539d165d736d
import Theorems.hex_41.hex_43.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_exists_form_of_mem_chartRingZ_91d68050c7c5
import Theorems.hex_8f.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_X_fe254689e74a
import Theorems.hex_46.hex_25.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_chartMon_a45d3a5ba838
import Theorems.hex_66.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_mul_ab632a27f9f6
import Theorems.hex_5b.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_homog_pow_6b433dca7f3d
import Theorems.hex_46.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_vanish_ad991e944a82
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.LiftBlockSections
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.Targets.LiftBlockSections
theorem _root_.solution [DecidableEq K] {r : ℕ} {y : (Σ k, ι k) → Ω} {v : Fin r → Ω} {N : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι} {a : ℕ}
    {B : ReciprocityTheory.ChartRestriction.G.Geo.HermLine (addIdx ι r)} (hB : B.a = unitDeg (none : Option K))
    (hv : ∀ j, v j ∈ chartLat y N.a a)
    (hmet : ∀ z ∈ mcPts (mCoordIdeal (addBlock y v)), ∀ j,
      secNormAt y N a (v j) (basePart₂ z) * B.h z = ‖z ⟨none, j⟩‖)
    (hlift : ∀ w ∈ mcPts (mCoordIdeal y), ∃ z ∈ mcPts (mCoordIdeal (addBlock y v)), basePart₂ z = w)
    {n : ℕ} {s : Ω} (hs : IsSmallH (mCoordIdeal (addBlock y v)) (addBlock y v) B n s) :
    IsSmallH (mCoordIdeal y) y N (a * n) s := by
  classical
  intro dg dh g h w hg hh hdeg he hw
  obtain ⟨z, hz, rfl⟩ := hlift w hw
  obtain ⟨j, hj⟩ := hz.1 none
  choose c hc using hw.1
  have hyc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k h0 => hc k (by
    have := SectionBounded.vanish hw (SectionBounded.homog_X (ι := ι) ⟨k, c k⟩) (by rw [aeval_X]; exact h0)
    simpa using this)

  obtain ⟨δ, e, he_h, he_v⟩ := SectionBounded.exists_form_of_mem_chartRingZ y c hyc (hv j c hyc)
  set t : K → ℤ := fun k => (a : ℤ) * N.a k with ht
  set β : K → ℕ := fun k => δ k + (-t k).toNat with hβ
  set γ : K → ℕ := fun k => (t k).toNat with hγ
  set q₁ := SectionBounded.chartMon c β with hq₁
  set r₁ := e * SectionBounded.chartMon c γ with hr₁
  have hq₁h : IsMultiHomog q₁ β := SectionBounded.homog_chartMon c β
  have hr₁h : IsMultiHomog r₁ (δ + γ) := SectionBounded.homog_mul he_h (SectionBounded.homog_chartMon c γ)
  have hdeg₁ : ∀ k, (((δ + γ) k : ℕ) : ℤ) = β k + t k := by
    intro k
    simp only [Pi.add_apply, hβ, hγ]
    omega
  have hval₁ : aeval y r₁ = v j * aeval y q₁ := by
    rw [hr₁, hq₁, map_mul, SectionBounded.aeval_chartMon, SectionBounded.aeval_chartMon, he_v]
    have hk : ∀ k, y ⟨k, c k⟩ ^ β k =
        y ⟨k, c k⟩ ^ (-((a : ℤ) * N.a k)) * y ⟨k, c k⟩ ^ δ k * y ⟨k, c k⟩ ^ γ k := by
      intro k
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hyc k), ← zpow_add₀ (hyc k)]
      congr 1
      simp only [hβ, hγ, ht]
      omega
    rw [Finset.prod_congr rfl fun k _ => hk k, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring

  set w := basePart₂ z with hw_def
  set σ := secNormAt y N a (v j) w with hσ
  have hBpos : 0 < B.h z := B.pos z hz.1
  have hZ : 0 < ‖z ⟨none, j⟩‖ := norm_pos_iff.mpr hj
  have hσB : σ * B.h z = ‖z ⟨none, j⟩‖ := hmet z hz j
  have hσpos : 0 < σ := by
    by_contra hle
    push Not at hle
    nlinarith
  have hQ : 0 < ‖eval w (map (Int.castRingHom ℂ) q₁)‖ := by
    rw [hq₁, SectionBounded.eval_chartMon]
    exact norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hc k))
  have hM : 0 < N.h w ^ a := pow_pos (N.pos w hw.1) _
  have hR : ‖eval w (map (Int.castRingHom ℂ) r₁)‖ ≤ σ * (‖eval w (map (Int.castRingHom ℂ) q₁)‖ * N.h w ^ a) := by
    have hS : {c' : ℝ | 0 ≤ c' ∧ IsBoundedAt y N a c' (v j) w}.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have : σ = 0 := by rw [hσ, secNormAt, hne, Real.sInf_empty]
      linarith
    rw [← div_le_iff₀ (mul_pos hQ hM)]
    refine le_csInf hS fun c' ⟨_, hc'⟩ => ?_
    rw [div_le_iff₀ (mul_pos hQ hM)]
    have := hc' (δ + γ) β r₁ q₁ hr₁h hq₁h (fun k => hdeg₁ k) hval₁
    linarith

  set G := rename (oldEmb r) g * rename (oldEmb r) (q₁ ^ n) * (X ⟨none, j⟩ : MRing (addIdx ι r)) ^ n with hG
  set H := rename (oldEmb r) h * rename (oldEmb r) (r₁ ^ n) with hH
  set dG : Option K → ℕ := (fun o => Option.elim o 0 dg) + (fun o => Option.elim o 0 (n • β)) +
      n • Pi.single (none : Option K) 1 with hdG
  set dH : Option K → ℕ := (fun o => Option.elim o 0 dh) + (fun o => Option.elim o 0 (n • (δ + γ))) with hdH
  have hGh : IsMultiHomog G dG :=
    SectionBounded.homog_mul (SectionBounded.homog_mul (homog_rename_old r hg)
      (homog_rename_old r (SectionBounded.homog_pow hq₁h n)))
      (SectionBounded.homog_pow (SectionBounded.homog_X (ι := addIdx ι r) ⟨none, j⟩) n)
  have hHh : IsMultiHomog H dH :=
    SectionBounded.homog_mul (homog_rename_old r hh) (homog_rename_old r (SectionBounded.homog_pow hr₁h n))
  have hdegGH : ∀ o, (dG o : ℤ) = dH o + n * B.a o := by
    intro o
    rw [hB, hdG, hdH]
    rcases o with _ | k
    · simp [unitDeg]
    · have h1 := hdeg k
      have h2 := hdeg₁ k
      simp only [Pi.add_apply, Pi.smul_apply, Option.elim_some, smul_eq_mul, Pi.single_apply, reduceCtorEq,
        if_false, mul_zero, add_zero, unitDeg] at h2 ⊢
      push_cast at h1 h2 ⊢
      simp only [ht] at h2
      linear_combination h1 - (n : ℤ) * h2
  have hvalGH : aeval (addBlock y v) G = s * aeval (addBlock y v) H := by
    have e1 : aeval (addBlock y v) G = aeval y g * aeval y q₁ ^ n * v j ^ n := by
      simp only [hG, map_mul, map_pow, aeval_rename, addBlock_comp_oldEmb, aeval_X]
      rfl
    have e2 : aeval (addBlock y v) H = aeval y h * aeval y r₁ ^ n := by
      simp only [hH, map_mul, map_pow, aeval_rename, addBlock_comp_oldEmb]
    rw [e1, e2, hval₁, he]
    ring
  have hsm := hs _ _ G H z hGh hHh hdegGH hvalGH hz
  simp only [hG, hH, map_mul, map_pow, eval_rename_old, map_X, eval_X, norm_mul, norm_pow] at hsm
  rw [← hw_def] at hsm

  set Gw := ‖eval w (map (Int.castRingHom ℂ) g)‖
  set Hw := ‖eval w (map (Int.castRingHom ℂ) h)‖
  set Q := ‖eval w (map (Int.castRingHom ℂ) q₁)‖
  set R := ‖eval w (map (Int.castRingHom ℂ) r₁)‖
  set M := N.h w ^ a
  have hb := B.h z
  have h1 : Gw * (Q * σ) ^ n * B.h z ^ n ≤ Hw * R ^ n * B.h z ^ n := by
    have e1 : Gw * (Q * σ) ^ n * B.h z ^ n = Gw * Q ^ n * ‖z ⟨none, j⟩‖ ^ n := by
      rw [← hσB]
      ring
    rw [e1]
    exact hsm
  have h2 : Gw * (Q * σ) ^ n ≤ Hw * R ^ n := le_of_mul_le_mul_right h1 (pow_pos hBpos n)
  have h3 : R ^ n ≤ (σ * (Q * M)) ^ n := pow_le_pow_left₀ (norm_nonneg _) hR n
  have h4 : Gw * (Q * σ) ^ n ≤ Hw * M ^ n * (Q * σ) ^ n := by
    calc Gw * (Q * σ) ^ n ≤ Hw * R ^ n := h2
      _ ≤ Hw * (σ * (Q * M)) ^ n := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
      _ = Hw * M ^ n * (Q * σ) ^ n := by ring
  have h5 := le_of_mul_le_mul_right h4 (pow_pos (mul_pos hQ hσpos) n)
  rw [pow_mul]
  exact h5
end GroundTheory.Heights₂.Heights.Targets.LiftBlockSections
