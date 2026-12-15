-- Prove2me | solution 1 for QuantumNoise.sbar_and_gain_asymmetry
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:08:24.908301+00:00
-- url     : https://prove2.me/submissions/356460ea-7433-4a97-bfcf-172b0eeff5d0

import Mathlib
import Definitions.hex_9d.hex_8a.Def_QuantumNoise_Detector
import Definitions.hex_3a.hex_fe.Def_QuantumNoise_S
import Definitions.hex_82.hex_d6.Def_QuantumNoise_Sbar
import Definitions.hex_53.hex_f4.Def_QuantumNoise_chi

open QuantumNoise MeasureTheory

namespace QNHelpers

variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜]

lemma state_star (ρ : 𝒜 →ₗ[ℂ] ℂ) (hρ : IsState ρ) (x : 𝒜) :
    ρ (star x) = starRingEnd ℂ (ρ x) := by
  have key : ∀ z : ℂ, ρ (star (1 + z • x) * (1 + z • x)) =
      ρ 1 + z * ρ x + starRingEnd ℂ z * ρ (star x) +
        (starRingEnd ℂ z * z) * ρ (star x * x) := by
    intro z
    have : star (1 + z • x) * (1 + z • x) =
        1 + z • x + (starRingEnd ℂ z) • star x + (starRingEnd ℂ z * z) • (star x * x) := by
      rw [star_add, star_smul, star_one]
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
        smul_smul]
      have : (star z : ℂ) = starRingEnd ℂ z := rfl
      rw [this, mul_comm z]; abel
    rw [this]; simp [map_add, map_smul, smul_eq_mul]
  have h1 := (hρ.2 (1 + (1:ℂ) • x)).1
  have h2 := (hρ.2 (1 + Complex.I • x)).1
  have h0 := (hρ.2 x).1
  rw [key, hρ.1] at h1 h2
  simp at h1 h2
  apply Complex.ext <;> simp <;> linarith

lemma corr_conj (P : StationaryDynamics 𝒜) (a b : 𝒜) (ha : star a = a) (hb : star b = b)
    (t : ℝ) : starRingEnd ℂ (P.ρ₀ (P.τ t a * b)) = P.ρ₀ (b * P.τ t a) := by
  rw [← state_star _ P.isState, star_mul, hb, ← map_star, ha]

lemma corr_shift (P : StationaryDynamics 𝒜) (a b : 𝒜) (t : ℝ) :
    P.ρ₀ (b * P.τ t a) = P.ρ₀ (P.τ (-t) b * a) := by
  rw [← P.stationary (-t) (b * P.τ t a), map_mul, ← P.τ_add, neg_add_cancel, P.τ_zero]

lemma corr_conj' (P : StationaryDynamics 𝒜) (a b : 𝒜) (ha : star a = a) (hb : star b = b)
    (t : ℝ) : starRingEnd ℂ (P.ρ₀ (b * P.τ t a)) = P.ρ₀ (P.τ t a * b) := by
  rw [← corr_conj P a b ha hb, Complex.conj_conj]

end QNHelpers

open QNHelpers

theorem solution {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]
    [StarModule ℂ 𝒜] (P : StationaryDynamics 𝒜) (D : Detector P) (ħ : ℝ) (hħ : 0 < ħ) (ω : ℝ) :
    Sbar P D.I D.F ω = (1 / 2 : ℂ) * (S P D.I D.F ω + starRingEnd ℂ (S P D.I D.F (-ω))) ∧
      chi P ħ D.I D.F ω - starRingEnd ℂ (chi P ħ D.F D.I ω) =
        -(Complex.I / (ħ : ℂ)) * (S P D.I D.F ω - starRingEnd ℂ (S P D.I D.F (-ω))) := by
  have hIm : D.I ∈ ({D.I, D.F} : Set 𝒜) := by simp
  have hFm : D.F ∈ ({D.I, D.F} : Set 𝒜) := by simp
  set f : ℝ → ℂ := fun t => P.ρ₀ (P.τ t D.I * D.F) with hf
  set g : ℝ → ℂ := fun t => P.ρ₀ (D.F * P.τ t D.I) with hg
  have fc : Continuous f := D.continuous_corr _ hIm _ hFm
  have fi : Integrable f := D.integrable_corr _ hIm _ hFm
  have gf : g = fun t => starRingEnd ℂ (f t) := by
    funext t; simp only [hf, hg]; rw [corr_conj P _ _ D.star_I D.star_F]
  have gc : Continuous g := by rw [gf]; exact Complex.continuous_conj.comp fc
  have gi : Integrable g := by
    refine fi.mono gc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [gf]; simp
  have ec : Continuous fun t : ℝ => Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) := by
    fun_prop
  have mulint : ∀ h : ℝ → ℂ, Continuous h → Integrable h →
      Integrable fun t : ℝ => Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) * h t := by
    intro h hc hi
    refine hi.mono (ec.mul hc).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  -- conj of S(-ω)
  have hconjS : starRingEnd ℂ (S P D.I D.F (-ω)) =
      ∫ t : ℝ, Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) * g t := by
    unfold S
    rw [← integral_conj]
    congr 1; funext t
    rw [map_mul, ← Complex.exp_conj, gf]
    congr 2
    simp [Complex.conj_ofReal]
  have hSdef : S P D.I D.F ω = ∫ t : ℝ, Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) * f t := rfl
  constructor
  · unfold Sbar
    rw [hconjS, hSdef, ← integral_add (mulint f fc fi) (mulint g gc gi)]
    congr 2; funext t
    simp only [hf, hg, map_add]; ring
  · -- h(t) = e^{iωt} (f t - g t)
    set h : ℝ → ℂ := fun t => Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I) * (f t - g t) with hh
    have hi : Integrable h := by
      have := (mulint f fc fi).sub (mulint g gc gi)
      refine this.congr (Filter.Eventually.of_forall fun t => ?_)
      simp only [hh, Pi.sub_apply]; ring
    have hS : S P D.I D.F ω - starRingEnd ℂ (S P D.I D.F (-ω)) = ∫ t, h t := by
      rw [hconjS, hSdef, ← integral_sub (mulint f fc fi) (mulint g gc gi)]
      congr 1; funext t; simp only [hh]; ring
    have hchi1 : chi P ħ D.I D.F ω = (-Complex.I / (ħ : ℂ)) * ∫ t in Set.Ioi 0, h t := by
      unfold chi
      rw [← integral_const_mul]
      congr 1; funext t
      simp only [hh, hf, hg, map_sub]; ring
    have hchi2 : starRingEnd ℂ (chi P ħ D.F D.I ω) =
        (Complex.I / (ħ : ℂ)) * ∫ t in Set.Iic 0, h t := by
      unfold chi
      rw [← integral_conj]
      have : (∫ t in Set.Iic 0, h t) = ∫ t in Set.Ioi 0, h (-t) := by
        rw [integral_comp_neg_Ioi]; simp
      rw [this, ← integral_const_mul]
      congr 1; funext t
      simp only [hh, hf, hg, map_mul, map_sub, map_div₀, map_neg, Complex.conj_I,
        Complex.conj_ofReal]
      rw [corr_conj P _ _ D.star_F D.star_I, corr_conj' P _ _ D.star_F D.star_I,
        corr_shift P D.F D.I, corr_shift P D.I D.F (-t), neg_neg, ← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, neg_neg]
      have e : Complex.exp (((ω * t : ℝ) : ℂ) * -Complex.I) =
          Complex.exp (((ω * -t : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [e]; ring
    rw [hchi1, hchi2, hS, ← integral_add_compl (s := Set.Iic (0:ℝ)) measurableSet_Iic hi,
      Set.compl_Iic]
    ring
