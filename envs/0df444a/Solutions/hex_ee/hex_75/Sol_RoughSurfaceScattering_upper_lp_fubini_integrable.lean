-- Prove2me | solution 1 for RoughSurfaceScattering.upper_lp_fubini_integrable
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T04:46:46.706615+00:00
-- url     : https://prove2.me/submissions/dc31c7cb-df5b-46b3-a913-a271d84f3782
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_e5.hex_0f.Thm_RoughSurfaceScattering_dPhi_line_decay
import Theorems.hex_ac.hex_f8.Thm_RoughSurfaceScattering_Gimp_line_curve_decay

open MeasureTheory Filter Topology
open RoughSurfaceScattering

namespace LFIF

lemma jb_int : Integrable (fun u : ℝ => (1 + |u|) ^ (-(3 / 2 : ℝ))) := by
  have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by simp; norm_num)
  simpa [Real.norm_eq_abs] using this

lemma jb_nonneg (u : ℝ) : 0 ≤ (1 + |u|) ^ (-(3 / 2 : ℝ)) :=
  Real.rpow_nonneg (by positivity) _

lemma g0_int : Integrable (fun p : ℝ × ℝ =>
    (1 + |p.2|) ^ (-(3 / 2 : ℝ)) * (1 + |p.2 - p.1|) ^ (-(3 / 2 : ℝ))) (volume.prod volume) := by
  have hc : Continuous (fun p : ℝ × ℝ =>
      (1 + |p.2|) ^ (-(3 / 2 : ℝ)) * (1 + |p.2 - p.1|) ^ (-(3 / 2 : ℝ))) := by
    refine Continuous.mul ?_ ?_
    · exact (by fun_prop : Continuous fun p : ℝ × ℝ => 1 + |p.2|).rpow_const
        (fun p => Or.inl (by positivity))
    · exact (by fun_prop : Continuous fun p : ℝ × ℝ => 1 + |p.2 - p.1|).rpow_const
        (fun p => Or.inl (by positivity))
  rw [integrable_prod_iff' hc.aestronglyMeasurable]
  refine ⟨Eventually.of_forall (fun t => ?_), ?_⟩
  · exact (jb_int.comp_sub_left t).const_mul ((1 + |t|) ^ (-(3 / 2 : ℝ)))
  · have e : (fun t : ℝ => ∫ s, ‖(1 + |(s, t).2|) ^ (-(3 / 2 : ℝ)) *
        (1 + |(s, t).2 - (s, t).1|) ^ (-(3 / 2 : ℝ))‖) =
        fun t => (1 + |t|) ^ (-(3 / 2 : ℝ)) * ∫ u, (1 + |u|) ^ (-(3 / 2 : ℝ)) := by
      funext t
      simp only
      have : (fun s : ℝ => ‖(1 + |t|) ^ (-(3 / 2 : ℝ)) * (1 + |t - s|) ^ (-(3 / 2 : ℝ))‖) =
          fun s => (1 + |t|) ^ (-(3 / 2 : ℝ)) * (1 + |t - s|) ^ (-(3 / 2 : ℝ)) := by
        funext s
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (jb_nonneg _) (jb_nonneg _))]
      rw [this, integral_const_mul]
      congr 1
      exact integral_sub_left_eq_self (fun u : ℝ => (1 + |u|) ^ (-(3 / 2 : ℝ))) volume t
    rw [e]
    exact jb_int.mul_const _

lemma int_prod (A : ℝ → ℂ) (K : ℝ → ℝ → ℂ) (u v : ℝ → ℂ) (CA CK Cu Cv : ℝ)
    (hA : Continuous A) (hK : Continuous (fun p : ℝ × ℝ => K p.2 p.1))
    (hu : Continuous u) (hv : Continuous v)
    (bA : ∀ t, ‖A t‖ ≤ CA * (1 + |t|) ^ (-(3 / 2 : ℝ)))
    (bK : ∀ t s, ‖K t s‖ ≤ CK * (1 + |t - s|) ^ (-(3 / 2 : ℝ)))
    (bu : ∀ s, ‖u s‖ ≤ Cu) (bv : ∀ s, ‖v s‖ ≤ Cv) :
    Integrable (fun p : ℝ × ℝ => A p.2 * (K p.2 p.1 * u p.1 * v p.1)) (volume.prod volume) := by
  have hCu : 0 ≤ Cu := (norm_nonneg _).trans (bu 0)
  have hCv : 0 ≤ Cv := (norm_nonneg _).trans (bv 0)
  have hCA : 0 ≤ CA := by
    have := (norm_nonneg _).trans (bA 0)
    simpa using this
  have hCK : 0 ≤ CK := by
    have := (norm_nonneg _).trans (bK 0 0)
    simpa using this
  refine (g0_int.const_mul (CA * CK * Cu * Cv)).mono' ?_ (Eventually.of_forall (fun p => ?_))
  · exact (hA.comp continuous_snd).mul
      (((hK.mul (hu.comp continuous_fst)).mul (hv.comp continuous_fst))) |>.aestronglyMeasurable
  · simp only [norm_mul]
    have h1 := bA p.2
    have h2 := bK p.2 p.1
    have h3 := bu p.1
    have h4 := bv p.1
    calc ‖A p.2‖ * (‖K p.2 p.1‖ * ‖u p.1‖ * ‖v p.1‖)
        ≤ (CA * (1 + |p.2|) ^ (-(3 / 2 : ℝ))) *
          (CK * (1 + |p.2 - p.1|) ^ (-(3 / 2 : ℝ)) * Cu * Cv) := by
          gcongr
      _ = CA * CK * Cu * Cv *
          ((1 + |p.2|) ^ (-(3 / 2 : ℝ)) * (1 + |p.2 - p.1|) ^ (-(3 / 2 : ℝ))) := by ring

end LFIF

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : fsup f < h)
    (x : R2) (hx : h < x 1) :
    Integrable (fun p : ℝ × ℝ => dPhi_dy2 kp x (pt p.2 h) *
      (Gimp kp hm 1 (pt p.2 h) (gpt f p.1) * ψ p.1 * (arcDen f p.1 : ℂ)))
      (volume.prod volume) ∧
    Integrable (fun p : ℝ × ℝ => dPhi_dy2 kp x (pt p.2 h) *
      (fderiv ℝ (fun y => Gimp kp hm 1 (pt p.2 h) y) (gpt f p.1) (normalUp f p.1) * φ p.1 *
        (arcDen f p.1 : ℂ)))
      (volume.prod volume) := by
  obtain ⟨cA, CA, bA⟩ := dPhi_line_decay kp hkp h x hx
  obtain ⟨cG, cN, CK, bK⟩ := Gimp_line_curve_decay f hf kp hkp hm hhm h hh
  obtain ⟨-, hdc, -, ⟨Cd, hCd⟩, -⟩ := hf
  have hac : Continuous (fun s => (arcDen f s : ℂ)) := by
    unfold arcDen; fun_prop
  have hab : ∀ s, ‖(arcDen f s : ℂ)‖ ≤ Real.sqrt (1 + Cd ^ 2) := by
    intro s
    have hn : 0 ≤ arcDen f s := Real.sqrt_nonneg _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
    unfold arcDen
    apply Real.sqrt_le_sqrt
    have := hCd s
    have : deriv f s ^ 2 ≤ Cd ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    linarith
  obtain ⟨Cψ, bψ⟩ := hψ.2.1
  obtain ⟨⟨hφc, Cφ, bφ⟩, -, -⟩ := hφ
  refine ⟨?_, ?_⟩
  · exact LFIF.int_prod (fun t => dPhi_dy2 kp x (pt t h))
      (fun t s => Gimp kp hm 1 (pt t h) (gpt f s)) ψ (fun s => (arcDen f s : ℂ))
      CA CK Cψ _ cA cG hψ.1 hac bA (fun t s => (bK t s).1) bψ hab
  · exact LFIF.int_prod (fun t => dPhi_dy2 kp x (pt t h))
      (fun t s => fderiv ℝ (fun y => Gimp kp hm 1 (pt t h) y) (gpt f s) (normalUp f s))
      φ (fun s => (arcDen f s : ℂ))
      CA CK Cφ _ cA cN hφc hac bA (fun t s => (bK t s).2) bφ hab
