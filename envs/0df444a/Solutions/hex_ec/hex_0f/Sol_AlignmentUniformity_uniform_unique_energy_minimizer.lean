-- Prove2me | solution 1 for AlignmentUniformity.uniform_unique_energy_minimizer
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:47:28.844509+00:00
-- url     : https://prove2.me/submissions/28d27e90-ad3b-4c7e-9ef9-3952ce20f273

import Mathlib
import Definitions.hex_b6.hex_fb.Def_AlignmentUniformity_Basic

open MeasureTheory Filter Topology

namespace AlignmentUniformity

theorem _root_.solution (d : ℕ) {t : ℝ} (ht : 0 < t) :
    IsSphereProb (sphereUnif (d + 1)) ∧
      ∀ μ : Measure (Vec (d + 1)), IsSphereProb μ →
        energy (gaussKernel t) (sphereUnif (d + 1)) (sphereUnif (d + 1)) ≤
            energy (gaussKernel t) μ μ ∧
          (energy (gaussKernel t) μ μ =
              energy (gaussKernel t) (sphereUnif (d + 1)) (sphereUnif (d + 1)) →
            μ = sphereUnif (d + 1)) := by
  have sphereProb : IsSphereProb (sphereUnif (d+1)) := by
    let σ := (volume : Measure (Vec (d+1))).toSphere
    have h0 : σ Set.univ ≠ 0 := by
      exact mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero _)
    haveI : IsProbabilityMeasure ((σ Set.univ)⁻¹ • σ) :=
      ⟨by simp [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]⟩
    constructor
    · exact Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
    · unfold sphereUnif
      rw [Measure.map_apply measurable_subtype_coe (Metric.isClosed_sphere.measurableSet.compl)]
      simp
  let E := Vec (d+1)
  let σ := sphereUnif (d+1)
  let cone (S : Set E) := Set.image2 (fun (r : ℝ) (x : E) => r • x)
    (Set.Ioo 0 1) ((Metric.sphere 0 1) ∩ S)
  have form (S : Set E) (hS : MeasurableSet S) :
      σ S = ((volume : Measure E).toSphere Set.univ)⁻¹ *
        ((Module.finrank ℝ E : ENNReal) * volume (cone S)) := by
    unfold σ sphereUnif
    rw [Measure.map_apply measurable_subtype_coe hS, Measure.smul_apply,
        Measure.toSphere_apply' _ (measurable_subtype_coe hS)]
    congr 3
    dsimp [cone]
    congr 1
    ext x
    simp [and_comm]
  have inv (L : E ≃ₗᵢ[ℝ] E) : σ.map L = σ := by
    ext S hS
    rw [Measure.map_apply L.continuous.measurable hS, form _ (L.continuous.measurable hS), form _ hS]
    have he : cone (L ⁻¹' S) = L ⁻¹' cone S := by
      ext x
      constructor
      · rintro ⟨r,hr,y,⟨hy,hs⟩,rfl⟩
        exact ⟨r,hr,L y,⟨by simpa only [Metric.mem_sphere,dist_zero_right,L.norm_map] using hy,hs⟩,(L.map_smul r y).symm⟩
      · rintro ⟨r,hr,y,⟨hy,hs⟩,h⟩
        refine ⟨r,hr,L.symm y,⟨by simpa only [Metric.mem_sphere,dist_zero_right,L.symm.norm_map] using hy,by simpa using hs⟩, L.injective ?_⟩
        simpa using h
    rw [he, L.measurePreserving.measure_preimage_emb L.toHomeomorph.measurableEmbedding]
  have pot (x y : E) (h : ‖x‖ = ‖y‖) :
      (∫ v, gaussKernel t x v ∂σ) = ∫ v, gaussKernel t y v ∂σ := by
    let L := (Submodule.span ℝ {x-y})ᗮ.reflection
    have hL : L x = y := Submodule.reflection_sub h
    calc
      _ = ∫ v, gaussKernel t y (L v) ∂σ := by
        apply integral_congr_ae
        filter_upwards with v
        rw [← hL]
        simp only [gaussKernel, ← L.map_sub, L.norm_map]
      _ = ∫ v, gaussKernel t y v ∂(σ.map L) := by
        rw [integral_map L.continuous.measurable.aemeasurable]
        unfold gaussKernel
        fun_prop
      _ = _ := by rw [inv]
  refine ⟨sphereProb, ?_⟩
  intro μ hμ
  letI := sphereProb.1
  letI := hμ.1
  let u : E := EuclideanSpace.single (0 : Fin (d+1)) (1 : ℝ)
  have hu : ‖u‖ = 1 := (EuclideanSpace.norm_single (0 : Fin (d+1)) (1 : ℝ)).trans norm_one
  let c := ∫ v, gaussKernel t u v ∂σ
  have mixed (ν : Measure E) (hν : IsSphereProb ν) : energy (gaussKernel t) ν σ = c := by
    letI := hν.1
    have he : ∀ᵐ x ∂ν, x ∈ Metric.sphere 0 1 := ae_iff.mpr hν.2
    calc
      _ = ∫ _ : E, c ∂ν := by
        apply integral_congr_ae
        filter_upwards [he] with x hx
        exact pot x u (by rw [hu]; exact mem_sphere_zero_iff_norm.mp hx)
      _ = c := by simp
  have rev : energy (gaussKernel t) σ μ = energy (gaussKernel t) μ σ := by
    unfold energy
    have hi : Integrable (Function.uncurry (gaussKernel (k := d+1) t)) (σ.prod μ) := by
      apply Integrable.of_bound (C := 1)
      · unfold Function.uncurry gaussKernel
        fun_prop
      · filter_upwards with p
        simp only [Function.uncurry,gaussKernel,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))
    rw [integral_integral_swap hi]
    apply integral_congr_ae
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with y
    unfold gaussKernel
    rw [norm_sub_rev]
  have strict (ν₁ ν₂ : Measure (Vec (d+1))) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
      0 ≤ signedEnergy (gaussKernel t) ν₁ ν₂ ∧
        (signedEnergy (gaussKernel t) ν₁ ν₂ = 0 → ν₁ = ν₂) := by
    let s := Real.sqrt (2*t)
    have hs : s ^ 2 = 2*t := Real.sq_sqrt (by positivity)
    have spectral (u v : Vec (d+1)) :
        (gaussKernel t u v : ℂ) = charFun (ProbabilityTheory.stdGaussian (Vec (d+1))) (s • (u-v)) := by
      rw [ProbabilityTheory.charFun_stdGaussian, gaussKernel, Complex.ofReal_exp]
      congr 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      push_cast
      have hs' : (s : ℂ)^2 = 2*(t : ℂ) := by exact_mod_cast hs
      linear_combination (‖u-v‖ : ℂ)^2 / 2 * hs'
    let γ := ProbabilityTheory.stdGaussian (Vec (d+1))
    let P (z x : Vec (d+1)) := Complex.exp ((inner ℝ x (s • z) : ℝ) * Complex.I)
    let F (z : Vec (d+1)) (p : Vec (d+1) × Vec (d+1)) :=
      P z p.1 * (starRingEnd ℂ) (P z p.2)
    have mass (μ ν : Measure (Vec (d+1))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
        (energy (gaussKernel t) μ ν : ℂ) =
          ∫ z, charFun μ (s • z) * (starRingEnd ℂ) (charFun ν (s • z)) ∂γ := by
      have intF : Integrable (Function.uncurry F) (γ.prod (μ.prod ν)) := by
        apply Integrable.of_bound (C := 1)
        · unfold Function.uncurry F P
          fun_prop
        · filter_upwards with x
          simp [Function.uncurry, F, P, Complex.norm_exp_ofReal_mul_I]
      have eqF (x y : Vec (d+1)) : (gaussKernel t x y : ℂ) = ∫ z, F z (x,y) ∂γ := by
        rw [spectral, charFun_apply]
        apply integral_congr_ae
        filter_upwards with z
        dsimp [F,P]
        rw [← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp [real_inner_smul_right, inner_sub_right, real_inner_comm z, mul_sub]
        <;> ring
      have ki : Integrable (fun p : Vec (d+1) × Vec (d+1) => (gaussKernel t p.1 p.2 : ℂ)) (μ.prod ν) := by
        apply Integrable.of_bound (C := 1)
        · unfold gaussKernel
          fun_prop
        · filter_upwards with p
          rw [Complex.norm_real, Real.norm_eq_abs, gaussKernel, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _))
      unfold energy
      push_cast
      simp_rw [← integral_complex_ofReal]
      rw [← integral_prod _ ki]
      calc
        _ = ∫ p, ∫ z, F z p ∂γ ∂(μ.prod ν) := integral_congr_ae (ae_of_all _ fun p => eqF p.1 p.2)
        _ = _ := by
          rw [← integral_integral_swap intF]
          apply integral_congr_ae
          filter_upwards [intF.prod_right_ae] with z hz
          rw [integral_prod (F z) hz]
          simp [F,P, integral_const_mul, integral_mul_const, integral_conj, charFun_apply]
    let A (μ : Measure (Vec (d+1))) (z : Vec (d+1)) := charFun μ (s • z)
    let B (μ ν : Measure (Vec (d+1))) (z : Vec (d+1)) := A μ z * (starRingEnd ℂ) (A ν z)
    have cont (μ : Measure (Vec (d+1))) [IsFiniteMeasure μ] : Continuous (A μ) :=
      continuous_charFun.comp (show Continuous (fun z : Vec (d+1) => s • z) by fun_prop)
    have intB (μ ν : Measure (Vec (d+1))) [IsFiniteMeasure μ] [IsFiniteMeasure ν] : Integrable (B μ ν) γ := by
      apply Integrable.of_bound (C := μ.real Set.univ * ν.real Set.univ)
      · exact ((cont μ).mul (Complex.continuous_conj.comp (cont ν))).aestronglyMeasurable
      · filter_upwards with z
        simpa [B,A] using mul_le_mul (norm_charFun_le (μ := μ) (s • z))
          (norm_charFun_le (μ := ν) (s • z)) (norm_nonneg _) (by positivity)
    let D (z : Vec (d+1)) := ‖A ν₁ z - A ν₂ z‖ ^ 2
    have diff (z : Vec (d+1)) : (D z : ℂ) =
        B ν₁ ν₁ z - B ν₁ ν₂ z - B ν₂ ν₁ z + B ν₂ ν₂ z := by
      simp only [D, Complex.ofReal_pow, B]
      rw [← Complex.mul_conj', map_sub]
      ring
    have integr : Integrable D γ := by
      refine Integrable.of_bound (f := D) (C := (ν₁.real Set.univ + ν₂.real Set.univ)^2) ?_ ?_
      · exact (((cont ν₁).sub (cont ν₂)).norm.pow 2).aestronglyMeasurable
      · filter_upwards with z
        change ‖(‖A ν₁ z - A ν₂ z‖ ^ 2 : ℝ)‖ ≤ _
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        apply pow_le_pow_left₀ (norm_nonneg _) _ 2
        exact (norm_sub_le _ _).trans (add_le_add (norm_charFun_le _) (norm_charFun_le _))
    have rep : signedEnergy (gaussKernel t) ν₁ ν₂ = ∫ z, D z ∂γ := by
      apply Complex.ofReal_injective
      rw [← integral_complex_ofReal]
      simp_rw [diff]
      rw [integral_add (f := fun x => B ν₁ ν₁ x - B ν₁ ν₂ x - B ν₂ ν₁ x) (((intB _ _).sub (intB _ _)).sub (intB _ _)) (intB _ _),
        integral_sub (f := fun x => B ν₁ ν₁ x - B ν₁ ν₂ x) ((intB _ _).sub (intB _ _)) (intB _ _), integral_sub (intB ν₁ ν₁) (intB ν₁ ν₂)]
      simp [signedEnergy, mass, B,A]
    rw [rep]
    refine ⟨integral_nonneg (fun z => sq_nonneg _), ?_⟩
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all γ (fun z => (sq_nonneg _ : 0 ≤ D z))) integr).mp he
    have ha : A ν₁ =ᵐ[γ] A ν₂ := by
      filter_upwards [hz] with z hz
      simpa [D,sub_eq_zero] using hz
    haveI : (ProbabilityTheory.gaussianReal 0 1).IsOpenPosMeasure :=
      ⟨fun U ho hn he => ho.measure_ne_zero (μ := volume) hn
        (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero he)⟩
    haveI : γ.IsOpenPosMeasure := by
      dsimp [γ]
      rw [← ProbabilityTheory.map_pi_eq_stdGaussian]
      exact (PiLp.continuous_toLp 2 _).isOpenPosMeasure_map (fun x => ⟨WithLp.ofLp x, rfl⟩)
    have allz := Measure.eq_of_ae_eq ha (cont ν₁) (cont ν₂)
    apply Measure.ext_of_charFun
    funext z
    have h := congrFun allz (s⁻¹ • z)
    simpa [A,smul_smul, mul_inv_cancel₀ (show s ≠ 0 from (Real.sqrt_pos.mpr (by positivity)).ne')] using h
  have H := strict μ σ
  have red : signedEnergy (gaussKernel t) μ σ = energy (gaussKernel t) μ μ - c := by
    rw [signedEnergy, rev, mixed μ hμ, mixed σ sphereProb]
    ring
  rw [red] at H
  change energy (gaussKernel t) σ σ ≤ _ ∧ (_ = energy (gaussKernel t) σ σ → _)
  rw [mixed σ sphereProb]
  exact ⟨sub_nonneg.mp H.1, fun h => H.2 (sub_eq_zero.mpr h)⟩

end AlignmentUniformity
