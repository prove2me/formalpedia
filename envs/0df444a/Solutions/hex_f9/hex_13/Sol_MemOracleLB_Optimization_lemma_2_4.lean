-- Prove2me | solution 1 for MemOracleLB.Optimization.lemma_2_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:54:28.608719+00:00
-- url     : https://prove2.me/submissions/e3d288d0-647c-4680-b536-978b29f5da92

import Mathlib
import Definitions.hex_12.hex_f7.Def_MemOracleLB_Optimization_Probability
import Theorems.hex_ef.hex_c8.Thm_SubdetDiameter_Gauss_stdGaussian_density
import Theorems.hex_4c.hex_7b.Thm_ConvexOptimization_prekopa_leindler

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.L24

noncomputable def phi (n : ℕ) (x : E n) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.sqrt n ^ n * Real.exp (-(n : ℝ) * ‖x‖ ^ 2 / 2)


lemma scaled_density (n : ℕ) (hn : 0 < n) :
    scaledGaussian n = (volume : Measure (E n)).withDensity (fun x => ENNReal.ofReal (phi n x)) := by
  set s : ℝ := Real.sqrt n with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hn)
  set g : E n → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-‖x‖ ^ 2 / 2)) with hg
  have hgm : Measurable g := by fun_prop
  ext A hA
  have hT : Measurable (fun x : E n => s⁻¹ • x) := by fun_prop
  rw [scaledGaussian, Measure.map_apply hT hA, SubdetDiameter.Gauss.stdGaussian_density,
    withDensity_apply _ (hA.preimage hT), withDensity_apply _ hA]
  let S : E n →ₗ[ℝ] E n := s • LinearMap.id
  have hdet : LinearMap.det S = s ^ n := by
    simp [S, LinearMap.det_smul]
  have hdet0 : LinearMap.det S ≠ 0 := by rw [hdet]; positivity
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (E n)) hdet0
  set h : E n → ℝ≥0∞ := ((fun x : E n => s⁻¹ • x) ⁻¹' A).indicator g with hh
  have hhm : Measurable h := hgm.indicator (hA.preimage hT)
  have key : ∫⁻ x, h (S x) = ENNReal.ofReal |(LinearMap.det S)⁻¹| * ∫⁻ x, h x := by
    rw [← lintegral_map hhm (by exact S.continuous_of_finiteDimensional.measurable), hmap,
      lintegral_smul_measure, smul_eq_mul]
  have key2 : ∫⁻ x, h x = ∫⁻ x, ENNReal.ofReal |LinearMap.det S| * h (S x) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, key, ← mul_assoc,
      ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ hdet0]
    simp
  rw [← lintegral_indicator (hA.preimage hT), ← hh, ← lintegral_indicator hA, key2]
  congr 1; ext x
  have hmem : (S x ∈ (fun x => s⁻¹ • x) ⁻¹' A) ↔ x ∈ A := by
    simp [S, smul_smul, inv_mul_cancel₀ hs.ne']
  by_cases hx : x ∈ A
  · rw [hh, Set.indicator_of_mem (hmem.2 hx), Set.indicator_of_mem hx, hdet, hg]
    simp only [S, LinearMap.smul_apply, LinearMap.id_apply]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [abs_of_pos (by positivity), norm_smul, Real.norm_of_nonneg hs.le, mul_pow,
      Real.sq_sqrt (by positivity), phi]
    rw [hsdef]; ring_nf
  · rw [hh, Set.indicator_of_notMem (mt hmem.1 hx), Set.indicator_of_notMem hx, mul_zero]


lemma exp_add_exp_neg_ge (t : ℝ) : 2 + t ^ 2 ≤ Real.exp t + Real.exp (-t) := by
  have h1 : Real.exp t + Real.exp (-t) = 2 * Real.cosh t := by rw [Real.cosh_eq]; ring
  have h2 : Real.cosh t = 1 + 2 * Real.sinh (t / 2) ^ 2 := by
    have := Real.cosh_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    rw [this, Real.cosh_sq]; ring
  have h3 : (t / 2) ^ 2 ≤ Real.sinh (t / 2) ^ 2 := by
    rcases le_total 0 (t / 2) with h | h
    · have := Real.self_le_sinh_iff.2 h
      nlinarith
    · have := Real.sinh_le_self_iff.2 h
      nlinarith
  rw [h1, h2]; nlinarith

lemma var_bound_abstract {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ) (hY : Measurable Y) (s : ℝ) (hs : 0 ≤ s)
    (hint : ∀ θ : ℝ, Integrable (fun ω => Real.exp (θ * Y ω)) μ)
    (hprod : ∀ θ : ℝ, (∫ ω, Real.exp (θ * Y ω) ∂μ) * (∫ ω, Real.exp (-θ * Y ω) ∂μ)
      ≤ Real.exp (θ ^ 2 * s)) :
    MemLp Y 2 μ ∧ variance Y μ ≤ s := by
  have hsq : Integrable (fun ω => Y ω ^ 2) μ := by
    refine Integrable.mono' ((hint 1).add (hint (-1))) (by fun_prop) (ae_of_all _ fun ω => ?_)
    have := exp_add_exp_neg_ge (Y ω)
    simp only [Pi.add_apply, one_mul, neg_mul, Real.norm_eq_abs, abs_pow, sq_abs]
    nlinarith
  have hL2 : MemLp Y 2 μ := (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).2 hsq
  refine ⟨hL2, ?_⟩
  have hY1 : Integrable Y μ := hL2.integrable one_le_two
  set m := ∫ ω, Y ω ∂μ with hm
  have hV : variance Y μ = ∫ ω, (Y ω - m) ^ 2 ∂μ := variance_eq_integral hY.aemeasurable
  set V := variance Y μ
  have hZ2 : Integrable (fun ω => (Y ω - m) ^ 2) μ := by
    have : (fun ω => (Y ω - m) ^ 2) = fun ω => Y ω ^ 2 - 2 * m * Y ω + m ^ 2 := by
      funext ω; ring
    rw [this]; exact (hsq.sub (hY1.const_mul _)).add (integrable_const _)
  -- key inequality for each θ
  have key : ∀ θ : ℝ, θ ^ 2 * V ≤ Real.exp (θ ^ 2 * s) - 1 := by
    intro θ
    have hA : ∀ t : ℝ, ∫ ω, Real.exp (t * (Y ω - m)) ∂μ =
        Real.exp (-t * m) * ∫ ω, Real.exp (t * Y ω) ∂μ := by
      intro t; rw [← integral_const_mul]; congr 1; funext ω
      rw [← Real.exp_add]; ring_nf
    have hIA : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * (Y ω - m))) μ := by
      intro t
      have : (fun ω => Real.exp (t * (Y ω - m))) = fun ω => Real.exp (-t * m) * Real.exp (t * Y ω) := by
        funext ω; rw [← Real.exp_add]; ring_nf
      rw [this]; exact (hint t).const_mul _
    have hge1 : ∀ t : ℝ, 1 ≤ ∫ ω, Real.exp (t * (Y ω - m)) ∂μ := by
      intro t
      have hI : Integrable (fun ω => t * (Y ω - m)) μ := (hY1.sub (integrable_const m)).const_mul t
      have h1 : ∫ ω, (1 + t * (Y ω - m)) ∂μ = 1 := by
        rw [integral_add (integrable_const _) hI,
          integral_const_mul, integral_sub hY1 (integrable_const _)]
        simp [← hm]
      rw [← h1]
      refine integral_mono ((integrable_const _).add hI) (hIA t) (fun ω => ?_)
      have := Real.add_one_le_exp (t * (Y ω - m)); simp only; linarith
    have hsum : 2 + θ ^ 2 * V ≤ (∫ ω, Real.exp (θ * (Y ω - m)) ∂μ) +
        ∫ ω, Real.exp (-θ * (Y ω - m)) ∂μ := by
      rw [← integral_add (hIA θ) (hIA (-θ)), hV]
      have h2 : ∫ ω, (2 + θ ^ 2 * (Y ω - m) ^ 2) ∂μ = 2 + θ ^ 2 * ∫ ω, (Y ω - m) ^ 2 ∂μ := by
        rw [integral_add (integrable_const _) (hZ2.const_mul _), integral_const_mul]; simp
      rw [← h2]
      refine integral_mono ((integrable_const _).add (hZ2.const_mul _)) ((hIA θ).add (hIA (-θ)))
        (fun ω => ?_)
      have := exp_add_exp_neg_ge (θ * (Y ω - m))
      simp only [neg_mul]; nlinarith
    have hprod' := hprod θ
    have hAB : (∫ ω, Real.exp (θ * (Y ω - m)) ∂μ) * (∫ ω, Real.exp (-θ * (Y ω - m)) ∂μ) =
        (∫ ω, Real.exp (θ * Y ω) ∂μ) * (∫ ω, Real.exp (-θ * Y ω) ∂μ) := by
      rw [hA, hA, show Real.exp (-θ * m) * (∫ ω, Real.exp (θ * Y ω) ∂μ) *
        (Real.exp (-(-θ) * m) * ∫ ω, Real.exp (-θ * Y ω) ∂μ) =
        (Real.exp (-θ * m) * Real.exp (-(-θ) * m)) * ((∫ ω, Real.exp (θ * Y ω) ∂μ) *
          ∫ ω, Real.exp (-θ * Y ω) ∂μ) by ring, ← Real.exp_add]
      simp
    have ha := hge1 θ; have hb := hge1 (-θ)
    nlinarith
  -- limit
  by_contra hcon
  push Not at hcon
  set d := V - s with hd
  have hdpos : 0 < d := by linarith
  set u := min (1 / (s + 1)) (d / (2 * (s ^ 2 + 1))) with hu
  have hu0 : 0 < u := lt_min (by positivity) (by positivity)
  have hu1 : u ≤ 1 / (s + 1) := min_le_left _ _
  have hu2 : u ≤ d / (2 * (s ^ 2 + 1)) := min_le_right _ _
  have hθ := key (Real.sqrt u)
  rw [Real.sq_sqrt hu0.le] at hθ
  have hus : |u * s| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    calc u * s ≤ 1 / (s + 1) * s := by gcongr
      _ ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  have hexp := Real.abs_exp_sub_one_sub_id_le hus
  have h3 : Real.exp (u * s) - 1 ≤ u * s + (u * s) ^ 2 := by
    have := (abs_le.1 hexp).2; linarith
  have h4 : u * V ≤ u * s + u * (u * s ^ 2) := by nlinarith
  have h5 : V ≤ s + u * s ^ 2 := by
    have := le_of_mul_le_mul_left (by linarith : u * V ≤ u * (s + u * s ^ 2)) hu0
    exact this
  have h6 : u * s ^ 2 < d := by
    calc u * s ^ 2 ≤ d / (2 * (s ^ 2 + 1)) * s ^ 2 := by gcongr
      _ < d := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  linarith


lemma phi_pos (n : ℕ) (hn : 0 < n) (x : E n) : 0 < phi n x := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold phi; positivity

lemma phi_meas (n : ℕ) : Measurable (phi n) := by unfold phi; fun_prop

lemma normsq_convex {n : ℕ} (x y : E n) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
  have h1 : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc _ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have h0 : 0 ≤ ‖a • x + b • y‖ := norm_nonneg _
  have h2 : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hb' : b = 1 - a := by linarith
    subst hb'; nlinarith [sq_nonneg (‖x‖ - ‖y‖), mul_nonneg ha hb]
  nlinarith [pow_le_pow_left₀ h0 h1 2]

lemma phi_lc (n : ℕ) (hn : 0 < n) (x y : E n) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : phi n x ^ a * phi n y ^ b ≤ phi n (a • x + b • y) := by
  have hx := phi_pos n hn x; have hy := phi_pos n hn y
  have hz := phi_pos n hn (a • x + b • y)
  rw [Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hy, ← Real.exp_add, ← Real.exp_log hz]
  apply Real.exp_le_exp.2
  set C := (Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.sqrt n ^ n with hCdef
  have hC : 0 < C := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have hlog : ∀ z : E n, Real.log (phi n z) = Real.log C + (-(n : ℝ) * ‖z‖ ^ 2 / 2) := by
    intro z; rw [phi, ← hCdef, Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
  rw [hlog, hlog, hlog]
  have h1 := normsq_convex x y a b ha hb hab
  have hnn : (0 : ℝ) ≤ n := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hnn
  have h3 : Real.log C * a + Real.log C * b = Real.log C := by rw [← mul_add, hab, mul_one]
  nlinarith

instance scaled_prob (n : ℕ) : IsProbabilityMeasure (scaledGaussian n) := by
  unfold scaledGaussian
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma interior_ae {n : ℕ} {F : Set (E n)} (hF : Convex ℝ F) :
    (interior F : Set (E n)) =ᵐ[volume] F := by
  have hfr := hF.addHaar_frontier (μ := (volume : Measure (E n)))
  refine (ae_eq_set).2 ⟨?_, ?_⟩
  · simp [Set.sdiff_eq_empty.2 interior_subset]
  · exact measure_mono_null (fun x hx => by rw [frontier]; exact ⟨subset_closure hx.1, hx.2⟩) hfr

noncomputable def dens (n : ℕ) (F : Set (E n)) (x : E n) : ℝ :=
  ((scaledGaussian n F).toReal)⁻¹ * (interior F).indicator (phi n) x

lemma dens_meas (n : ℕ) (F : Set (E n)) : Measurable (dens n F) :=
  measurable_const.mul ((phi_meas n).indicator isOpen_interior.measurableSet)

lemma ofReal_K {n : ℕ} {F : Set (E n)} (hp : 0 < scaledGaussian n F) :
    ENNReal.ofReal ((scaledGaussian n F).toReal)⁻¹ = (scaledGaussian n F)⁻¹ := by
  have hfin : scaledGaussian n F ≠ ⊤ := measure_ne_top _ _
  rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hp.ne' hfin), ENNReal.ofReal_toReal hfin]

lemma restrict_interior {n : ℕ} (hn : 0 < n) {F : Set (E n)} (hF : Convex ℝ F) :
    (scaledGaussian n).restrict F =
      volume.withDensity ((interior F).indicator (fun x => ENNReal.ofReal (phi n x))) := by
  have hac : scaledGaussian n ≪ volume := by
    rw [scaled_density n hn]; exact withDensity_absolutelyContinuous _ _
  have hae : (interior F) =ᵐ[scaledGaussian n] F := hac.ae_eq (interior_ae hF)
  rw [← Measure.restrict_congr_set hae, scaled_density n hn,
    restrict_withDensity isOpen_interior.measurableSet,
    withDensity_indicator isOpen_interior.measurableSet]

lemma measure_interior {n : ℕ} (hn : 0 < n) {F : Set (E n)} (hF : Convex ℝ F) :
    scaledGaussian n (interior F) = scaledGaussian n F := by
  have hac : scaledGaussian n ≪ volume := by
    rw [scaled_density n hn]; exact withDensity_absolutelyContinuous _ _
  exact measure_congr (hac.ae_eq (interior_ae hF))

lemma cond_eq {n : ℕ} (hn : 0 < n) {F : Set (E n)} (hF : Convex ℝ F)
    (hp : 0 < scaledGaussian n F) :
    cond (scaledGaussian n) F = volume.withDensity (fun x => ENNReal.ofReal (dens n F x)) := by
  have hinv : (scaledGaussian n F)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hp.ne'
  show (scaledGaussian n F)⁻¹ • (scaledGaussian n).restrict F = _
  rw [restrict_interior hn hF, ← withDensity_smul' _ _ hinv]
  congr 1; funext x
  simp only [Pi.smul_apply, smul_eq_mul, dens]
  rw [ENNReal.ofReal_mul (by positivity), ofReal_K hp]
  congr 1
  by_cases hx : x ∈ interior F
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

lemma dens_nonneg {n : ℕ} (hn : 0 < n) (F : Set (E n)) (x : E n) : 0 ≤ dens n F x :=
  mul_nonneg (by positivity) (Set.indicator_nonneg (fun y _ => (phi_pos n hn y).le) x)

lemma dens_lc {n : ℕ} (hn : 0 < n) {F : Set (E n)} (hF : Convex ℝ F) :
    ConvexOptimization.LogConcaveOn Set.univ (dens n F) := by
  refine ⟨fun x _ => dens_nonneg hn F x, ?_⟩
  intro x _ y _ a b ha hb hab
  set K := ((scaledGaussian n F).toReal)⁻¹ with hKdef
  have hK : 0 ≤ K := by positivity
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases hb.eq_or_lt with rfl | hb'
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  by_cases hx : x ∈ interior F
  · by_cases hy : y ∈ interior F
    · have hz : a • x + b • y ∈ interior F := hF.interior hx hy ha hb hab
      simp only [dens, ← hKdef, Set.indicator_of_mem hx, Set.indicator_of_mem hy,
        Set.indicator_of_mem hz]
      rw [Real.mul_rpow hK (phi_pos n hn x).le, Real.mul_rpow hK (phi_pos n hn y).le]
      have h1 := phi_lc n hn x y a b ha hb hab
      have hKab : K ^ a * K ^ b = K := by
        rw [← Real.rpow_add' hK (by rw [hab]; norm_num), hab, Real.rpow_one]
      calc K ^ a * phi n x ^ a * (K ^ b * phi n y ^ b)
          = (K ^ a * K ^ b) * (phi n x ^ a * phi n y ^ b) := by ring
        _ ≤ K * phi n (a • x + b • y) := by rw [hKab]; exact mul_le_mul_of_nonneg_left h1 hK
    · have : dens n F y = 0 := by simp [dens, Set.indicator_of_notMem hy]
      rw [this, Real.zero_rpow hb'.ne', mul_zero]; exact dens_nonneg hn F _
  · have : dens n F x = 0 := by simp [dens, Set.indicator_of_notMem hx]
    rw [this, Real.zero_rpow ha'.ne', zero_mul]; exact dens_nonneg hn F _

/-- shifted Gaussian mass of the interior -/
noncomputable def G (n : ℕ) (F : Set (E n)) (v : E n) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal ((interior F).indicator (fun _ => (1 : ℝ)) (y + v) * phi n y)

lemma G_meas_integrand (n : ℕ) (F : Set (E n)) (v : E n) :
    Measurable (fun y : E n =>
      ENNReal.ofReal ((interior F).indicator (fun _ => (1 : ℝ)) (y + v) * phi n y)) := by
  refine (Measurable.mul ?_ (phi_meas n)).ennreal_ofReal
  exact (measurable_const.indicator isOpen_interior.measurableSet).comp (measurable_id.add_const v)

lemma G_zero {n : ℕ} (hn : 0 < n) {F : Set (E n)} (hF : Convex ℝ F) :
    G n F 0 = scaledGaussian n F := by
  have : (fun y : E n => ENNReal.ofReal ((interior F).indicator (fun _ => (1 : ℝ)) (y + 0) * phi n y))
      = (interior F).indicator (fun x => ENNReal.ofReal (phi n x)) := by
    funext y
    by_cases hy : y ∈ interior F
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]
  rw [G, this, lintegral_indicator isOpen_interior.measurableSet,
    ← withDensity_apply _ isOpen_interior.measurableSet, ← scaled_density n hn,
    measure_interior hn hF]

lemma G_le_one {n : ℕ} (hn : 0 < n) (F : Set (E n)) (v : E n) : G n F v ≤ 1 := by
  calc G n F v ≤ ∫⁻ y, ENNReal.ofReal (phi n y) := by
        refine lintegral_mono (fun y => ENNReal.ofReal_le_ofReal ?_)
        have := phi_pos n hn y
        by_cases h : y + v ∈ interior F
        · simp [Set.indicator_of_mem h]
        · simpa [Set.indicator_of_notMem h] using this.le
    _ = 1 := by
        rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← scaled_density n hn,
          measure_univ]

lemma G_pl {n : ℕ} (hn : 0 < n) {F : Set (E n)} (hF : Convex ℝ F) (v : E n) :
    G n F v * G n F (-v) ≤ G n F 0 ^ 2 := by
  have hpl := ConvexOptimization.prekopa_leindler (n := n) (1 / 2) (by norm_num) (by norm_num)
    _ _ _ (G_meas_integrand n F v) (G_meas_integrand n F (-v)) (G_meas_integrand n F 0) (by
      intro x y
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      by_cases hx : x + v ∈ interior F
      · by_cases hy : y + -v ∈ interior F
        · have hz : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y + 0 ∈ interior F := by
            have := hF.interior hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
            convert this using 1
            simp only [smul_add, smul_neg, add_zero]; abel
          simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hy, Set.indicator_of_mem hz,
            one_mul]
          rw [ENNReal.ofReal_rpow_of_nonneg (phi_pos n hn x).le (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (phi_pos n hn y).le (by norm_num),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (phi_pos n hn x).le _)]
          exact ENNReal.ofReal_le_ofReal (phi_lc n hn x y _ _ (by norm_num) (by norm_num)
            (by norm_num))
        · simp [Set.indicator_of_notMem hy]
      · simp [Set.indicator_of_notMem hx])
  simp only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hpl
  change G n F v ^ (1 / 2 : ℝ) * G n F (-v) ^ (1 / 2 : ℝ) ≤ G n F 0 at hpl
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at hpl
  have h2 := pow_le_pow_left₀ bot_le hpl 2
  rwa [← ENNReal.rpow_mul_natCast, show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num,
    ENNReal.rpow_one] at h2

lemma mgf_eq {n : ℕ} (hn : 0 < n) {F : Set (E n)} (hF : Convex ℝ F)
    (hp : 0 < scaledGaussian n F) (w : E n) (θ : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (θ * ⟪w, x⟫)) ∂(cond (scaledGaussian n) F) =
      ENNReal.ofReal (((scaledGaussian n F).toReal)⁻¹ *
        Real.exp (θ ^ 2 * ‖w‖ ^ 2 / (2 * n))) * G n F ((θ / n) • w) := by
  rw [cond_eq hn hF hp, lintegral_withDensity_eq_lintegral_mul _ (dens_meas n F).ennreal_ofReal
    (by fun_prop)]
  set v : E n := (θ / n) • w with hv
  have hG : G n F v = ∫⁻ x, ENNReal.ofReal
      ((interior F).indicator (fun _ => (1 : ℝ)) x * phi n (x - v)) := by
    rw [G, ← lintegral_add_right_eq_self (μ := (volume : Measure (E n))) (fun x => ENNReal.ofReal
      ((interior F).indicator (fun _ => (1 : ℝ)) x * phi n (x - v))) v]
    simp only [add_sub_cancel_right]
  rw [hG, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; funext x
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (dens_nonneg hn F x), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hx : x ∈ interior F
  · simp only [dens, Set.indicator_of_mem hx, one_mul]
    have hexp : Real.exp (-(n : ℝ) * ‖x‖ ^ 2 / 2) * Real.exp (θ * ⟪w, x⟫) =
        Real.exp (θ ^ 2 * ‖w‖ ^ 2 / (2 * n)) * Real.exp (-(n : ℝ) * ‖x - v‖ ^ 2 / 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [norm_sub_sq_real, hv, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, real_inner_comm]
      field_simp
      ring
    rw [phi, phi]
    linear_combination (((scaledGaussian n F).toReal)⁻¹ *
      ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.sqrt n ^ n)) * hexp
  · simp [dens, Set.indicator_of_notMem hx]

theorem main (n : ℕ) (hn : 0 < n) (F : Set (E n))
    (hF : Convex ℝ F) (hp : 0 < scaledGaussian n F) :
    HasDensity (cond (scaledGaussian n) F) ∧
    LogConcaveLaw (cond (scaledGaussian n) F) ∧
    CovarianceBound (cond (scaledGaussian n) F) (1 / n) := by
  have hμ : IsProbabilityMeasure (cond (scaledGaussian n) F) := cond_isProbabilityMeasure hp.ne'
  have hfin : scaledGaussian n F ≠ ⊤ := measure_ne_top _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [HasDensity, cond_eq hn hF hp]; exact withDensity_absolutelyContinuous _ _
  · refine ⟨dens n F, ?_, dens_lc hn hF, cond_eq hn hF hp⟩
    refine ⟨(dens_meas n F).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (dens_nonneg hn F))]
    have h1 : (volume.withDensity (fun x => ENNReal.ofReal (dens n F x))) Set.univ = 1 := by
      rw [← cond_eq hn hF hp]; exact measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    rw [h1]; exact ENNReal.one_lt_top
  · set μ := cond (scaledGaussian n) F with hμdef
    have hKG : ENNReal.ofReal ((scaledGaussian n F).toReal)⁻¹ * G n F 0 = 1 := by
      rw [ofReal_K hp, G_zero hn hF, ENNReal.inv_mul_cancel hp.ne' hfin]
    have hw : ∀ w : E n, MemLp (fun x => ⟪w, x⟫) 2 μ ∧
        variance (fun x => ⟪w, x⟫) μ ≤ ‖w‖ ^ 2 / n := by
      intro w
      have hM : ∀ θ : ℝ, (∫⁻ x, ENNReal.ofReal (Real.exp (θ * ⟪w, x⟫)) ∂μ) *
          (∫⁻ x, ENNReal.ofReal (Real.exp (-θ * ⟪w, x⟫)) ∂μ) ≤
          ENNReal.ofReal (Real.exp (θ ^ 2 * (‖w‖ ^ 2 / n))) := by
        intro θ
        rw [hμdef, mgf_eq hn hF hp w θ, mgf_eq hn hF hp w (-θ)]
        have hv : ((-θ) / n) • w = -((θ / n) • w) := by rw [neg_div, neg_smul]
        rw [hv, show (-θ) ^ 2 = θ ^ 2 by ring,
          ENNReal.ofReal_mul (by positivity)]
        set e := Real.exp (θ ^ 2 * ‖w‖ ^ 2 / (2 * n)) with he
        set K := ENNReal.ofReal ((scaledGaussian n F).toReal)⁻¹
        calc K * ENNReal.ofReal e * G n F ((θ / n) • w) *
              (K * ENNReal.ofReal e * G n F (-((θ / n) • w)))
            = (K * ENNReal.ofReal e) ^ 2 * (G n F ((θ / n) • w) * G n F (-((θ / n) • w))) := by
              ring
          _ ≤ (K * ENNReal.ofReal e) ^ 2 * G n F 0 ^ 2 := by gcongr; exact G_pl hn hF _
          _ = ENNReal.ofReal e ^ 2 * (K * G n F 0) ^ 2 := by ring
          _ = ENNReal.ofReal (Real.exp (θ ^ 2 * (‖w‖ ^ 2 / n))) := by
              rw [hKG, one_pow, mul_one, ← ENNReal.ofReal_pow (Real.exp_pos _).le, sq,
                ← Real.exp_add]
              congr 2; ring
      have hMfin : ∀ θ : ℝ, ∫⁻ x, ENNReal.ofReal (Real.exp (θ * ⟪w, x⟫)) ∂μ ≠ ⊤ := by
        intro θ
        rw [hμdef, mgf_eq hn hF hp w θ]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top
          (G_le_one hn F _))
      have hmeas : Measurable (fun x : E n => ⟪w, x⟫) := (continuous_const.inner continuous_id).measurable
      have hint : ∀ θ : ℝ, Integrable (fun x => Real.exp (θ * ⟪w, x⟫)) μ := by
        intro θ
        refine (integrable_toReal_of_lintegral_ne_top (by fun_prop) (hMfin θ)).congr
          (ae_of_all _ fun x => ?_)
        simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
      have hintg : ∀ θ : ℝ, ∫ x, Real.exp (θ * ⟪w, x⟫) ∂μ =
          (∫⁻ x, ENNReal.ofReal (Real.exp (θ * ⟪w, x⟫)) ∂μ).toReal := by
        intro θ
        exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => (Real.exp_pos _).le)
          (hint θ).aestronglyMeasurable
      refine var_bound_abstract μ _ hmeas _ (by positivity) hint (fun θ => ?_)
      rw [hintg, hintg, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (hM θ)
    refine ⟨?_, fun w => ?_⟩
    · have : (fun x : E n => ‖x‖ ^ 2) =
          fun x => ∑ i, (⟪EuclideanSpace.single i (1 : ℝ), x⟫) ^ 2 := by
        funext x; rw [EuclideanSpace.real_norm_sq_eq]; simp [EuclideanSpace.inner_single_left]
      rw [SecondMomentFinite, this]
      exact integrable_finsetSum _ (fun i _ => (hw _).1.integrable_sq)
    · have := (hw w).2
      calc variance (fun x => ⟪w, x⟫) μ ≤ ‖w‖ ^ 2 / n := this
        _ = 1 / n * ‖w‖ ^ 2 := by ring
end MemOracleLB.Optimization.L24

open MemOracleLB.Optimization in
theorem solution (n : ℕ) (hn : 0 < n) (F : Set (E n))
    (hF : Convex ℝ F) (hp : 0 < scaledGaussian n F) :
    HasDensity (cond (scaledGaussian n) F) ∧
    LogConcaveLaw (cond (scaledGaussian n) F) ∧
    CovarianceBound (cond (scaledGaussian n) F) (1 / n) :=
  MemOracleLB.Optimization.L24.main n hn F hF hp
