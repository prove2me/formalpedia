-- Prove2me | solution 1 for RGGThreshold.rbc_sph_moments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:40:54.577621+00:00
-- url     : https://prove2.me/submissions/2f4b6295-09e8-4960-8490-45d091688dd5

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Theorems.hex_c9.hex_1b.Thm_GaussianPerimeter_uniformSphere_cap_le_capTail
import Theorems.hex_a0.hex_f1.Thm_GaussianPerimeter_capTail_le
import Theorems.hex_2a.hex_7f.Thm_GaussianPerimeter_uniformSphere_inner_eq_of_norm_eq

open MeasureTheory

namespace RGGThreshold.RBC

abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin m)

lemma nontrivial_euc (m : ℕ) (hm : 1 ≤ m) : Nontrivial (Euc m) :=
  ⟨⟨EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ), 0, by
    intro h
    have := congrArg (fun v : Euc m => v ⟨0, hm⟩) h
    simp at this⟩⟩

lemma unif_prob (m : ℕ) (hm : 1 ≤ m) : IsProbabilityMeasure (RGGDetect.unifSphere m) := by
  have := nontrivial_euc m hm
  exact (inferInstance : IsProbabilityMeasure (GaussianPerimeter.uniformSphere (Euc m)))

lemma firstCoord_eq (m : ℕ) (hm : 1 ≤ m) :
    (firstCoord : RGGDetect.Sph m → ℝ) =
      fun u : RGGDetect.Sph m => inner ℝ (EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)) (u : Euc m) := by
  funext u
  simp [firstCoord, EuclideanSpace.inner_single_left, show 0 < m by omega]

lemma map_inner_eq (m : ℕ) (hm : 1 ≤ m) (x : Euc m) (hx : ‖x‖ = 1) :
    (RGGDetect.unifSphere m).map (fun u : RGGDetect.Sph m => inner ℝ x (u : Euc m)) = sphMarg m := by
  have := nontrivial_euc m hm
  have := unif_prob m hm
  unfold sphMarg
  rw [firstCoord_eq m hm]
  have hmeas : ∀ y : Euc m, Measurable (fun u : RGGDetect.Sph m => inner ℝ y (u : Euc m)) := by
    intro y; exact (continuous_const.inner continuous_subtype_val).measurable
  haveI : IsFiniteMeasure ((RGGDetect.unifSphere m).map
      (fun u : RGGDetect.Sph m => inner ℝ x (u : Euc m))) := inferInstance
  apply Measure.ext_of_Ici
  intro c
  rw [Measure.map_apply (hmeas _) measurableSet_Ici, Measure.map_apply (hmeas _) measurableSet_Ici]
  have h1 : ∀ y : Euc m, (fun u : RGGDetect.Sph m => inner ℝ y (u : Euc m)) ⁻¹' Set.Ici c =
      {u : RGGDetect.Sph m | inner ℝ y (u : Euc m) < c}ᶜ := by
    intro y; ext u; simp
  have hms : ∀ y : Euc m, MeasurableSet {u : RGGDetect.Sph m | inner ℝ y (u : Euc m) < c} :=
    fun y => measurableSet_lt (hmeas y) measurable_const
  rw [h1, h1, measure_compl (hms _) (measure_ne_top _ _), measure_compl (hms _) (measure_ne_top _ _)]
  have hn : ‖x‖ = ‖EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)‖ := by simp [hx]
  have := GaussianPerimeter.uniformSphere_inner_eq_of_norm_eq (E := Euc m) hn c
  change GaussianPerimeter.uniformSphere (Euc m) Set.univ - GaussianPerimeter.uniformSphere (Euc m) _ =
    GaussianPerimeter.uniformSphere (Euc m) Set.univ - GaussianPerimeter.uniformSphere (Euc m) _
  rw [this]


lemma meas_inner (m : ℕ) (y : Euc m) :
    Measurable (fun u : RGGDetect.Sph m => inner ℝ y (u : Euc m)) :=
  (continuous_const.inner continuous_subtype_val).measurable

lemma norm_coe_sph (m : ℕ) (u : RGGDetect.Sph m) : ‖(u : Euc m)‖ = 1 := by
  simpa using u.2

lemma abs_inner_le_one (m : ℕ) (x : Euc m) (hx : ‖x‖ = 1) (u : RGGDetect.Sph m) :
    |inner ℝ x (u : Euc m)| ≤ 1 := by
  have := abs_real_inner_le_norm x (u : Euc m)
  rw [hx, norm_coe_sph] at this; simpa using this

lemma integrable_of_cont (m : ℕ) (hm : 1 ≤ m) (g : RGGDetect.Sph m → ℝ) (hg : Continuous g) :
    Integrable g (RGGDetect.unifSphere m) := by
  have : CompactSpace (RGGDetect.Sph m) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have := unif_prob m hm
  obtain ⟨C, hC⟩ := (isCompact_range hg).isBounded.exists_norm_le
  exact (integrable_const C).mono' hg.aestronglyMeasurable (ae_of_all _ fun u => hC _ ⟨u, rfl⟩)

lemma integral_sphMarg (m : ℕ) (hm : 1 ≤ m) (f : ℝ → ℝ) (hf : Continuous f) (x : Euc m)
    (hx : ‖x‖ = 1) :
    ∫ t, f t ∂(sphMarg m) = ∫ u, f (inner ℝ x (u : Euc m)) ∂(RGGDetect.unifSphere m) := by
  rw [← map_inner_eq m hm x hx, integral_map (meas_inner m x).aemeasurable hf.aestronglyMeasurable]

lemma sphMarg_prob (m : ℕ) (hm : 1 ≤ m) : IsProbabilityMeasure (sphMarg m) := by
  have := unif_prob m hm
  unfold sphMarg
  exact Measure.isProbabilityMeasure_map (by rw [firstCoord_eq m hm]; exact (meas_inner m _).aemeasurable)

lemma norm_single_one (m : ℕ) (k : Fin m) : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by
  simp

lemma inner_single_coe (m : ℕ) (k : Fin m) (u : RGGDetect.Sph m) :
    inner ℝ (EuclideanSpace.single k (1 : ℝ)) (u : Euc m) = (u : Euc m) k := by
  simp [EuclideanSpace.inner_single_left]

lemma sphMarg_neg (m : ℕ) (hm : 1 ≤ m) : (sphMarg m).map (fun t => -t) = sphMarg m := by
  have e0 := EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)
  rw [← map_inner_eq m hm (EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)) (norm_single_one m _),
    Measure.map_map measurable_neg (meas_inner m _)]
  have : (fun t : ℝ => -t) ∘ (fun u : RGGDetect.Sph m =>
      inner ℝ (EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)) (u : Euc m)) =
      fun u : RGGDetect.Sph m => inner ℝ (-EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)) (u : Euc m) := by
    funext u; simp [inner_neg_left]
  rw [this, map_inner_eq m hm _ (by rw [norm_neg]; exact norm_single_one m _),
    map_inner_eq m hm _ (norm_single_one m _)]

lemma sphMarg_ae_abs_le (m : ℕ) (hm : 1 ≤ m) : ∀ᵐ t ∂(sphMarg m), |t| ≤ 1 := by
  rw [← map_inner_eq m hm (EuclideanSpace.single (⟨0, hm⟩ : Fin m) (1 : ℝ)) (norm_single_one m _)]
  rw [ae_map_iff (meas_inner m _).aemeasurable (measurableSet_le continuous_abs.measurable measurable_const)]
  exact ae_of_all _ fun u => abs_inner_le_one m _ (norm_single_one m _) u

lemma sphMarg_sq (m : ℕ) (hm : 1 ≤ m) : ∫ t, t ^ 2 ∂(sphMarg m) = 1 / m := by
  have := unif_prob m hm
  have hk : ∀ k : Fin m, ∫ u, ((u : Euc m) k) ^ 2 ∂(RGGDetect.unifSphere m) = ∫ t, t ^ 2 ∂(sphMarg m) := by
    intro k
    rw [integral_sphMarg m hm (fun t => t ^ 2) (by fun_prop) _ (norm_single_one m k)]
    simp_rw [inner_single_coe]
  have hsum : ∫ u, ∑ k : Fin m, ((u : Euc m) k) ^ 2 ∂(RGGDetect.unifSphere m) = 1 := by
    have : ∀ u : RGGDetect.Sph m, ∑ k : Fin m, ((u : Euc m) k) ^ 2 = 1 := by
      intro u; rw [← EuclideanSpace.real_norm_sq_eq, norm_coe_sph]; norm_num
    simp_rw [this]; simp
  rw [integral_finsetSum _ (fun k _ => integrable_of_cont m hm _ (by fun_prop))] at hsum
  simp_rw [hk] at hsum
  simp at hsum
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  field_simp
  linarith [hsum]

lemma pow4_div_sqrt2 (a : ℝ) : (a / Real.sqrt 2) ^ 4 = a ^ 4 / 4 := by
  rw [div_pow]
  have : Real.sqrt 2 ^ 4 = 4 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
      _ = 4 := by rw [h2]; norm_num
  rw [this]

lemma sphMarg_four (m : ℕ) (hm : 1 ≤ m) :
    (∫ t, t ^ 4 ∂(sphMarg m)) * ((m : ℝ) * ((m : ℝ) + 2) / 3) = 1 := by
  have := unif_prob m hm
  set M4 := ∫ t, t ^ 4 ∂(sphMarg m) with hM4
  have hk : ∀ k : Fin m, ∫ u, ((u : Euc m) k) ^ 4 ∂(RGGDetect.unifSphere m) = M4 := by
    intro k
    rw [hM4, integral_sphMarg m hm (fun t => t ^ 4) (by fun_prop) _ (norm_single_one m k)]
    simp_rw [inner_single_coe]
  -- mixed moments
  have hmix : ∀ k l : Fin m, k ≠ l →
      ∫ u, ((u : Euc m) k) ^ 2 * ((u : Euc m) l) ^ 2 ∂(RGGDetect.unifSphere m) = M4 / 3 := by
    intro k l hkl
    have hort : inner ℝ (EuclideanSpace.single k (1 : ℝ)) (EuclideanSpace.single l (1 : ℝ)) = 0 := by
      simp [EuclideanSpace.inner_single_left, hkl]
    have hnp : ‖(1 / Real.sqrt 2) • (EuclideanSpace.single k (1 : ℝ) + EuclideanSpace.single l (1 : ℝ))‖ = 1 := by
      rw [norm_smul]
      have : ‖EuclideanSpace.single k (1 : ℝ) + EuclideanSpace.single l (1 : ℝ)‖ = Real.sqrt 2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, hort, norm_single_one, norm_single_one]
        norm_num
      rw [this]; have h2 : (0:ℝ) < Real.sqrt 2 := by positivity
      simp [abs_of_pos h2, h2.ne']
    have hnm : ‖(1 / Real.sqrt 2) • (EuclideanSpace.single k (1 : ℝ) - EuclideanSpace.single l (1 : ℝ))‖ = 1 := by
      rw [norm_smul]
      have : ‖EuclideanSpace.single k (1 : ℝ) - EuclideanSpace.single l (1 : ℝ)‖ = Real.sqrt 2 := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, hort, norm_single_one, norm_single_one]
        norm_num
      rw [this]; have h2 : (0:ℝ) < Real.sqrt 2 := by positivity
      simp [abs_of_pos h2, h2.ne']
    have hp := integral_sphMarg m hm (fun t => t ^ 4) (by fun_prop) _ hnp
    have hq := integral_sphMarg m hm (fun t => t ^ 4) (by fun_prop) _ hnm
    have ep : ∀ u : RGGDetect.Sph m, inner ℝ ((1 / Real.sqrt 2) • (EuclideanSpace.single k (1 : ℝ) +
        EuclideanSpace.single l (1 : ℝ))) (u : Euc m) = ((u : Euc m) k + (u : Euc m) l) / Real.sqrt 2 := by
      intro u; rw [real_inner_smul_left, inner_add_left, inner_single_coe, inner_single_coe]; ring
    have em : ∀ u : RGGDetect.Sph m, inner ℝ ((1 / Real.sqrt 2) • (EuclideanSpace.single k (1 : ℝ) -
        EuclideanSpace.single l (1 : ℝ))) (u : Euc m) = ((u : Euc m) k - (u : Euc m) l) / Real.sqrt 2 := by
      intro u; rw [real_inner_smul_left, inner_sub_left, inner_single_coe, inner_single_coe]; ring
    simp only [ep, em, pow4_div_sqrt2] at hp hq
    have hid : ∀ u : RGGDetect.Sph m, ((u : Euc m) k) ^ 2 * ((u : Euc m) l) ^ 2 =
        (((u : Euc m) k + (u : Euc m) l) ^ 4 / 4 + ((u : Euc m) k - (u : Euc m) l) ^ 4 / 4 -
          ((u : Euc m) k) ^ 4 / 2 - ((u : Euc m) l) ^ 4 / 2) / 3 := by
      intro u; ring
    simp_rw [hid]
    have I := fun (g : RGGDetect.Sph m → ℝ) (hg : Continuous g) => integrable_of_cont m hm g hg
    rw [integral_div, integral_sub, integral_sub, integral_add, ← hp, ← hq, integral_div,
      integral_div, hk, hk]
    · ring
    all_goals first
      | exact I _ (by fun_prop)
      | exact (I _ (by fun_prop)).add (I _ (by fun_prop))
      | exact ((I _ (by fun_prop)).add (I _ (by fun_prop))).sub (I _ (by fun_prop))
  have hsum : ∫ u, (∑ k : Fin m, ((u : Euc m) k) ^ 2) ^ 2 ∂(RGGDetect.unifSphere m) = 1 := by
    have : ∀ u : RGGDetect.Sph m, (∑ k : Fin m, ((u : Euc m) k) ^ 2) ^ 2 = 1 := by
      intro u; rw [← EuclideanSpace.real_norm_sq_eq, norm_coe_sph]; norm_num
    simp_rw [this]; simp
  have hexp : ∀ u : RGGDetect.Sph m, (∑ k : Fin m, ((u : Euc m) k) ^ 2) ^ 2 =
      ∑ k : Fin m, ∑ l : Fin m, ((u : Euc m) k) ^ 2 * ((u : Euc m) l) ^ 2 := by
    intro u; rw [sq, Finset.sum_mul_sum]
  simp_rw [hexp] at hsum
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _
    (fun l _ => integrable_of_cont m hm _ (by fun_prop)))] at hsum
  have hkl : ∀ k : Fin m, ∫ u, ∑ l : Fin m, ((u : Euc m) k) ^ 2 * ((u : Euc m) l) ^ 2
      ∂(RGGDetect.unifSphere m) = M4 / 3 * m + 2 * M4 / 3 := by
    intro k
    rw [integral_finsetSum _ (fun l _ => integrable_of_cont m hm _ (by fun_prop))]
    have : ∀ l : Fin m, ∫ u, ((u : Euc m) k) ^ 2 * ((u : Euc m) l) ^ 2 ∂(RGGDetect.unifSphere m) =
        M4 / 3 + (if k = l then 2 * M4 / 3 else 0) := by
      intro l
      by_cases h : k = l
      · subst h; simp only [if_true]
        have : ∀ u : RGGDetect.Sph m, ((u : Euc m) k) ^ 2 * ((u : Euc m) k) ^ 2 = ((u : Euc m) k) ^ 4 := by
          intro u; ring
        simp_rw [this, hk]; ring
      · rw [if_neg h, hmix k l h]; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp; ring
  simp_rw [hkl] at hsum
  simp at hsum
  linarith [hsum]

lemma sphMarg_four_le (m : ℕ) (hm : 1 ≤ m) : ∫ t, t ^ 4 ∂(sphMarg m) ≤ 3 / (m : ℝ) ^ 2 := by
  have h := sphMarg_four m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < (m : ℝ) * ((m : ℝ) + 2) / 3 := by positivity
  have hM : ∫ t, t ^ 4 ∂(sphMarg m) = 1 / ((m : ℝ) * ((m : ℝ) + 2) / 3) := by
    field_simp; linarith
  rw [hM, div_le_div_iff₀ hpos (by positivity)]
  nlinarith


lemma capNormalizer_ge (n : ℕ) (hn : 2 ≤ n) :
    1 / Real.sqrt n ≤ GaussianPerimeter.capNormalizer n := by
  unfold GaussianPerimeter.capNormalizer GaussianPerimeter.capProfile
  set r : ℝ := ((n : ℝ) - 2) / 2 with hrdef
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ r := by rw [hrdef]; linarith
  have hn0 : (0 : ℝ) < n := by positivity
  set a : ℝ := 1 / Real.sqrt (2 * n) with hadef
  have ha0 : 0 < a := by positivity
  have hs1 : (1 : ℝ) ≤ Real.sqrt (2 * n) := by
    calc (1 : ℝ) = Real.sqrt 1 := by simp
      _ ≤ Real.sqrt (2 * n) := Real.sqrt_le_sqrt (by linarith)
  have ha1 : a ≤ 1 := by rw [hadef, div_le_one (by positivity)]; exact hs1
  have hcont : Continuous (fun u : ℝ => (1 - u ^ 2) ^ r) :=
    (Real.continuous_rpow_const hr).comp (by fun_prop)
  have hint : ∀ b c : ℝ, IntervalIntegrable (fun u : ℝ => (1 - u ^ 2) ^ r) volume b c :=
    fun b c => hcont.intervalIntegrable b c
  have h1 : ∫ u in (-a)..a, (1 - u ^ 2) ^ r ≤ ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ r := by
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) ha1
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact Real.rpow_nonneg (by nlinarith [hu.1, hu.2]) _
    · exact hint _ _
  have ha2 : a ^ 2 = 1 / (2 * n) := by
    rw [hadef, div_pow, Real.sq_sqrt (by positivity)]; ring
  have hq : 1 / (2 * (n : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hb0 : 0 < 1 - 1 / (2 * (n : ℝ)) := by linarith
  have h2 : ∫ u in (-a)..a, (3 / 4 : ℝ) ≤ ∫ u in (-a)..a, (1 - u ^ 2) ^ r := by
    apply intervalIntegral.integral_mono_on (by linarith) (by simp) (hint _ _)
    intro u hu
    have hu2 : u ^ 2 ≤ a ^ 2 := by nlinarith [hu.1, hu.2]
    have hb : 1 - 1 / (2 * (n : ℝ)) ≤ 1 - u ^ 2 := by linarith
    calc (3 / 4 : ℝ) = 1 + ((n : ℝ) / 2) * (-(1 / (2 * n))) := by field_simp; ring
      _ ≤ (1 + (-(1 / (2 * (n : ℝ))))) ^ ((n : ℝ) / 2) :=
          one_add_mul_self_le_rpow_one_add (by linarith) (by linarith)
      _ = (1 - 1 / (2 * (n : ℝ))) ^ ((n : ℝ) / 2) := by ring_nf
      _ ≤ (1 - 1 / (2 * (n : ℝ))) ^ r :=
          Real.rpow_le_rpow_of_exponent_ge hb0 (by linarith [show (0:ℝ) < 1 / (2 * n) by positivity])
            (by rw [hrdef]; linarith)
      _ ≤ (1 - u ^ 2) ^ r := Real.rpow_le_rpow hb0.le hb hr
  have h3 : ∫ u in (-a)..a, (3 / 4 : ℝ) = 2 * a * (3 / 4) := by simp; ring
  have h4 : 1 / Real.sqrt n ≤ 2 * a * (3 / 4) := by
    rw [hadef, Real.sqrt_mul (by norm_num)]
    have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
    have hs2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hs20 : 0 < Real.sqrt 2 := by positivity
    rw [show 2 * (1 / (Real.sqrt 2 * Real.sqrt n)) * (3 / 4) = (3 / 2) / (Real.sqrt 2 * Real.sqrt n) by
      field_simp; ring]
    rw [div_le_div_iff₀ hsn (by positivity)]
    nlinarith
  linarith

lemma capTail_nonneg' (n : ℕ) (hn : 2 ≤ n) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ GaussianPerimeter.capTail n x := by
  unfold GaussianPerimeter.capTail
  apply div_nonneg
  · apply intervalIntegral.integral_nonneg hx1
    intro u hu
    unfold GaussianPerimeter.capProfile
    apply Real.rpow_nonneg
    nlinarith [hu.1, hu.2]
  · have := capNormalizer_ge n hn
    have : 0 < 1 / Real.sqrt n := by
      have : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      positivity
    linarith

lemma capTail_bound (n : ℕ) (hn : 2 ≤ n) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    GaussianPerimeter.capTail n x ≤ Real.exp (-((n : ℝ) * x ^ 2 / 2)) / (Real.sqrt n * x) := by
  have h := GaussianPerimeter.capTail_le hn hx0 hx1.le
  have hc := capNormalizer_ge n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hnum : (1 - x ^ 2) ^ ((n : ℝ) / 2) ≤ Real.exp (-((n : ℝ) * x ^ 2 / 2)) := by
    have h1 : 1 - x ^ 2 ≤ Real.exp (-(x ^ 2)) := by linarith [Real.add_one_le_exp (-(x ^ 2))]
    have h0 : 0 ≤ 1 - x ^ 2 := by nlinarith
    calc (1 - x ^ 2) ^ ((n : ℝ) / 2) ≤ (Real.exp (-(x ^ 2))) ^ ((n : ℝ) / 2) :=
          Real.rpow_le_rpow h0 h1 (by positivity)
      _ = Real.exp (-((n : ℝ) * x ^ 2 / 2)) := by rw [← Real.exp_mul]; ring_nf
  have hden : Real.sqrt n * x ≤ (n : ℝ) * x * GaussianPerimeter.capNormalizer n := by
    have : Real.sqrt n * x = (n : ℝ) * x * (1 / Real.sqrt n) := by
      field_simp; rw [Real.sq_sqrt hn0.le]
    rw [this]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  refine h.trans ?_
  have hnum0 : 0 ≤ (1 - x ^ 2) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (by nlinarith) _
  calc (1 - x ^ 2) ^ ((n : ℝ) / 2) / ((n : ℝ) * x * GaussianPerimeter.capNormalizer n)
      ≤ (1 - x ^ 2) ^ ((n : ℝ) / 2) / (Real.sqrt n * x) :=
        div_le_div_of_nonneg_left hnum0 (by positivity) hden
    _ ≤ Real.exp (-((n : ℝ) * x ^ 2 / 2)) / (Real.sqrt n * x) :=
        div_le_div_of_nonneg_right hnum (by positivity)

lemma sphMarg_tail (m : ℕ) (hm : 3 ≤ m) (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    (sphMarg m).real {t | x ≤ |t|} ≤
      2 * Real.exp (-(((m : ℝ) - 1) * x ^ 2 / 2)) / (Real.sqrt ((m : ℝ) - 1) * x) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hn : 2 ≤ n := by omega
  have hm1 : 1 ≤ n + 1 := by omega
  have := sphMarg_prob (n + 1) hm1
  have hcast : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
  rw [hcast]
  have hset : {t : ℝ | x ≤ |t|} = Set.Ici x ∪ Set.Iic (-x) := by
    ext t; simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ici, Set.mem_Iic, le_abs']; tauto
  rw [hset]
  have hsym : (sphMarg (n + 1)).real (Set.Iic (-x)) = (sphMarg (n + 1)).real (Set.Ici x) := by
    conv_lhs => rw [← sphMarg_neg (n + 1) hm1]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1; ext t; simp [neg_le]
  have hcap : (sphMarg (n + 1)).real (Set.Ici x) ≤ GaussianPerimeter.capTail n x := by
    rw [← map_inner_eq (n + 1) hm1 _ (norm_single_one (n + 1) ⟨0, hm1⟩)]
    rw [map_measureReal_apply (meas_inner _ _) measurableSet_Ici]
    have h := GaussianPerimeter.uniformSphere_cap_le_capTail n hn
      (norm_single_one (n + 1) ⟨0, hm1⟩) hx0 hx1
    exact ENNReal.toReal_le_of_le_ofReal (capTail_nonneg' n hn x hx0.le hx1.le) h
  have hb := capTail_bound n hn x hx0 hx1
  calc (sphMarg (n + 1)).real (Set.Ici x ∪ Set.Iic (-x))
      ≤ (sphMarg (n + 1)).real (Set.Ici x) + (sphMarg (n + 1)).real (Set.Iic (-x)) :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-((n : ℝ) * x ^ 2 / 2)) / (Real.sqrt n * x) := by
        rw [hsym, mul_div_assoc]; linarith


lemma integrable_sphMarg (m : ℕ) (hm : 1 ≤ m) (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable f (sphMarg m) := by
  rw [← map_inner_eq m hm _ (norm_single_one m (⟨0, hm⟩ : Fin m))]
  exact (integrable_map_measure hf.aestronglyMeasurable (meas_inner m _).aemeasurable).2
    (integrable_of_cont m hm _ (hf.comp (continuous_const.inner continuous_subtype_val)))

end RGGThreshold.RBC

open RGGThreshold in
theorem solution (m : ℕ) (hm : 1 ≤ m) :
    IsProbabilityMeasure (sphMarg m) ∧
    (sphMarg m).map (fun t : ℝ => -t) = sphMarg m ∧
    (∀ᵐ t ∂(sphMarg m), |t| ≤ 1) ∧
    (∀ f : ℝ → ℝ, Continuous f → Integrable f (sphMarg m)) ∧
    ∫ t, t ^ 2 ∂(sphMarg m) = 1 / (m : ℝ) ∧
    ∫ t, t ^ 4 ∂(sphMarg m) ≤ 3 / (m : ℝ) ^ 2 :=
  ⟨RBC.sphMarg_prob m hm, RBC.sphMarg_neg m hm, RBC.sphMarg_ae_abs_le m hm,
    RBC.integrable_sphMarg m hm, RBC.sphMarg_sq m hm, RBC.sphMarg_four_le m hm⟩
