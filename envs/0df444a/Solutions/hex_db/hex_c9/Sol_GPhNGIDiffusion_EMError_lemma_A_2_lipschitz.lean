-- Prove2me | solution 1 for GPhNGIDiffusion.EMError.lemma_A_2_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:07:03.231431+00:00
-- url     : https://prove2.me/submissions/7bfbcbdb-4efa-4fc4-82cd-b397a3601839

import Mathlib
import Definitions.hex_94.hex_f8.Def_EthierKurtz_SDEState
import Definitions.hex_0a.hex_d4.Def_GPhNGIDiffusion_EMError_Model
import Definitions.hex_3e.hex_4c.Def_GPhNGIDiffusion_EMError_EulerMaruyama


open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace A2
open GPhNGIDiffusion.EMError

variable {d : ℕ}

abbrev E (d : ℕ) := EthierKurtz.SDEState d

lemma mv_mv (A B : Matrix (Fin d) (Fin d) ℝ) (v : E d) : mv A (mv B v) = mv (A * B) v := by
  simp [mv, Matrix.mulVec_mulVec]

lemma mv_one (v : E d) : mv (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
  simp [mv]

lemma mv_cont (A : Matrix (Fin d) (Fin d) ℝ) : Continuous (mv A) := by
  have : mv A = fun v => Matrix.toEuclideanCLM (𝕜 := ℝ) A v := by
    funext v; rfl
  rw [this]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous

/-- Uniform ellipticity forces `σ` to be invertible. -/
lemma sigma_det_ne (M : Model d) : M.σ.det ≠ 0 := by
  obtain ⟨c, hc, hell⟩ := M.hell
  intro h0
  rw [← Matrix.det_transpose, ← Matrix.exists_mulVec_eq_zero_iff] at h0
  obtain ⟨ξ, hξ, h⟩ := h0
  have h1 := hell ξ
  rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero, dotProduct_zero] at h1
  have h2 : ξ ⬝ᵥ ξ = 0 := by
    have := dotProduct_self_star_nonneg ξ
    simp only [star_trivial] at this
    nlinarith
  exact hξ (dotProduct_self_eq_zero.1 h2)

lemma sigma_mul_inv (M : Model d) : M.σ * M.σ⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (sigma_det_ne M))

/-- The Euler–Maruyama step map `z ↦ x + η b(x) + √η σ z`. -/
noncomputable def emMap (b : E d → E d) (σ : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) (x : E d) (z : E d) :
    E d := x + η • b x + Real.sqrt η • mv σ z

lemma emMap_surj (M : Model d) (b : E d → E d) (η : ℝ) (hη : 0 < η) (x : E d) :
    Function.Surjective (emMap b M.σ η x) := by
  intro w
  refine ⟨mv M.σ⁻¹ ((Real.sqrt η)⁻¹ • (w - x - η • b x)), ?_⟩
  have hs : Real.sqrt η ≠ 0 := (Real.sqrt_pos.2 hη).ne'
  simp only [emMap, mv_mv, sigma_mul_inv, mv_one, smul_smul, mul_inv_cancel₀ hs, one_smul]
  abel

lemma emMap_cont (b : E d → E d) (hb : Continuous b) (σ : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) :
    Continuous (fun p : E d × E d => emMap b σ η p.1 p.2) := by
  unfold emMap
  have := mv_cont σ
  fun_prop

instance gaussianReal_openPos : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
  (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure

instance stdGaussian_openPos : Measure.IsOpenPosMeasure (stdGaussian (E d)) := by
  rw [← map_pi_eq_stdGaussian]
  exact (PiLp.continuous_toLp 2 _).isOpenPosMeasure_map (WithLp.toLp_surjective 2)

lemma emStep_eq (b : E d → E d) (σ : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) (x : E d) :
    emStep b σ η x = (stdGaussian (E d)).map (emMap b σ η x) := rfl

lemma emStep_measurable (b : E d → E d) (hb : Continuous b) (σ : Matrix (Fin d) (Fin d) ℝ) (η : ℝ) :
    Measurable (emStep b σ η) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hc := emMap_cont b hb σ η
  have hS : MeasurableSet ((fun p : E d × E d => emMap b σ η p.1 p.2) ⁻¹' s) :=
    hc.measurable hs
  have key : ∀ x, emStep b σ η x s =
      stdGaussian (E d) (Prod.mk x ⁻¹' ((fun p : E d × E d => emMap b σ η p.1 p.2) ⁻¹' s)) := by
    intro x
    rw [emStep_eq, Measure.map_apply _ hs]
    · rfl
    · exact (hc.comp (Continuous.prodMk_right x)).measurable
  simp_rw [key]
  exact measurable_measure_prodMk_left hS

lemma emStep_univ (b : E d → E d) (hb : Continuous b) (σ : Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    (x : E d) : emStep b σ η x Set.univ = 1 := by
  rw [emStep_eq, Measure.map_apply _ MeasurableSet.univ]
  · simp
  · exact ((emMap_cont b hb σ η).comp (Continuous.prodMk_right x)).measurable

lemma emStep_open_pos (M : Model d) (b : E d → E d) (hb : Continuous b) (η : ℝ) (hη : 0 < η)
    (x : E d) {U : Set (E d)} (hU : IsOpen U) (hne : U.Nonempty) : 0 < emStep b M.σ η x U := by
  have hc : Continuous (emMap b M.σ η x) := (emMap_cont b hb M.σ η).comp (Continuous.prodMk_right x)
  rw [emStep_eq, Measure.map_apply hc.measurable hU.measurableSet]
  obtain ⟨w, hw⟩ := hne
  obtain ⟨z, hz⟩ := emMap_surj M b η hη x w
  exact (hU.preimage hc).measure_pos (stdGaussian (E d)) ⟨z, by simp [hz, hw]⟩

lemma emLaw_univ (b : E d → E d) (hb : Continuous b) (σ : Matrix (Fin d) (Fin d) ℝ) (η : ℝ)
    (x : E d) (k : ℕ) : emLaw b σ η (Measure.dirac x) k Set.univ = 1 := by
  induction k with
  | zero => simp [emLaw]
  | succ k ih =>
    simp only [emLaw]
    rw [Measure.bind_apply MeasurableSet.univ (emStep_measurable b hb σ η).aemeasurable]
    simp_rw [emStep_univ b hb σ η]
    simp [ih]

lemma emLaw_open_pos (M : Model d) (b : E d → E d) (hb : Continuous b) (η : ℝ) (hη : 0 < η)
    (x : E d) (k : ℕ) {U : Set (E d)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < emLaw b M.σ η (Measure.dirac x) (k + 1) U := by
  simp only [emLaw]
  rw [Measure.bind_apply hU.measurableSet (emStep_measurable b hb M.σ η).aemeasurable]
  rw [pos_iff_ne_zero]
  intro h0
  rw [lintegral_eq_zero_iff (show Measurable fun z => emStep b M.σ η z U from
    (Measure.measurable_coe hU.measurableSet).comp (emStep_measurable b hb M.σ η))] at h0
  have h1 : emLaw b M.σ η (Measure.dirac x) k {z | emStep b M.σ η z U ≠ 0} = 0 := h0
  have h2 : {z | emStep b M.σ η z U ≠ 0} = Set.univ := by
    ext z; simp [(emStep_open_pos M b hb η hη z hU hne).ne']
  rw [h2, emLaw_univ b hb M.σ η x k] at h1
  exact one_ne_zero h1

lemma drift_cont (M : Model d) : Continuous M.drift := by
  unfold Model.drift
  have h1 : Continuous fun x : E d => Matrix.mulVec M.R (WithLp.ofLp x) :=
    (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 _))
  have h2 : Continuous fun x : E d => ∑ i, x i := by fun_prop
  exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)

theorem irreducible_main {d : ℕ} (M : Model d) (η : ℝ) (hη : 0 < η) :
    ∀ k : ℕ, 1 ≤ k → ∀ (x y : EthierKurtz.SDEState d) (r : ℝ), 0 < r →
      0 < emLaw M.drift M.σ η (Measure.dirac x) k (Metric.closedBall y r) := by
  intro k hk x y r hr
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact (emLaw_open_pos M M.drift (drift_cont M) η hη x k Metric.isOpen_ball
    (Metric.nonempty_ball.2 hr)).trans_le (measure_mono Metric.ball_subset_closedBall)

end A2


open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace A2

/-- the standard normal density `φ` -/
noncomputable abbrev φ0 : ℝ → ℝ := gaussianPDFReal 0 1

lemma phi_eq (x : ℝ) : φ0 x = (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
  simp [φ0, gaussianPDFReal]

lemma phi_cont : Continuous φ0 := by
  have : φ0 = fun x => (√(2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := funext phi_eq
  rw [this]; fun_prop

lemma phi_nonneg (x : ℝ) : 0 ≤ φ0 x := gaussianPDFReal_nonneg _ _ _

lemma phi_deriv (t r : ℝ) :
    HasDerivAt (fun r => φ0 (t - r)) ((t - r) * φ0 (t - r)) r := by
  have hf : (fun r => φ0 (t - r)) = fun r => (√(2 * Real.pi))⁻¹ * Real.exp (-((t - r) ^ 2) / 2) :=
    funext fun r => phi_eq _
  rw [hf, phi_eq]
  have h1 : HasDerivAt (fun r => -((t - r) ^ 2) / 2) (t - r) r := by
    have h0 : HasDerivAt (fun r => t - r) (-1) r := (hasDerivAt_id r).const_sub t
    exact ((h0.pow 2).neg.div_const 2).congr_deriv (by push_cast; ring)
  exact ((h1.exp).const_mul (√(2 * Real.pi))⁻¹).congr_deriv (by ring)

/-- `E|ξ| ≤ 1` for a standard normal `ξ`, as a Lebesgue integral of `|t| φ(t)`. -/
lemma abs_moment_le : ∫⁻ t, ENNReal.ofReal |t * φ0 t| ≤ 1 := by
  have h1 : ∀ t, ENNReal.ofReal |t * φ0 t| = gaussianPDF 0 1 t * ENNReal.ofReal |t| := by
    intro t
    rw [abs_mul, abs_of_nonneg (phi_nonneg t), mul_comm, ENNReal.ofReal_mul (phi_nonneg t)]
    rfl
  simp_rw [h1]
  rw [show ∫⁻ t, gaussianPDF 0 1 t * ENNReal.ofReal |t|
      = ∫⁻ t, ENNReal.ofReal |t| ∂(volume.withDensity (gaussianPDF 0 1)) from
    (lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)).symm,
    ← gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hint : Integrable (fun t : ℝ => (1 + t ^ 2) / 2) (gaussianReal 0 1) := by
    have h2 : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
      (memLp_id_gaussianReal 2).integrable_sq
    exact ((integrable_const 1).add h2).div_const 2
  calc ∫⁻ t, ENNReal.ofReal |t| ∂gaussianReal 0 1
      ≤ ∫⁻ t, ENNReal.ofReal ((1 + t ^ 2) / 2) ∂gaussianReal 0 1 := by
        apply lintegral_mono; intro t
        apply ENNReal.ofReal_le_ofReal
        nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
    _ = ENNReal.ofReal (∫ t, (1 + t ^ 2) / 2 ∂gaussianReal 0 1) :=
        (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => by positivity)).symm
    _ = 1 := by
        have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
        rw [variance_eq_integral measurable_id'.aemeasurable] at hv
        simp only [integral_id_gaussianReal] at hv
        have h2 : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 1) :=
          (memLp_id_gaussianReal 2).integrable_sq
        rw [integral_div, integral_add (integrable_const 1) h2]
        have : ∫ t, t ^ 2 ∂gaussianReal 0 1 = 1 := by
          simpa using hv
        simp [this]

/-- `∫ |φ(t-a) - φ(t)| dt ≤ |a|` -/
lemma shift_L1 (a : ℝ) :
    ∫⁻ t, ENNReal.ofReal |φ0 (t - a) - φ0 t| ≤ ENNReal.ofReal |a| := by
  set ψ : ℝ → ℝ := fun s => s * φ0 s with hψ
  have hψc : Continuous ψ := continuous_id.mul phi_cont
  -- pointwise bound
  have hpt : ∀ t, ENNReal.ofReal |φ0 (t - a) - φ0 t|
      ≤ ∫⁻ r in uIcc 0 a, ENNReal.ofReal |ψ (t - r)| := by
    intro t
    have hcont : Continuous fun r => ψ (t - r) := hψc.comp (continuous_const.sub continuous_id)
    have hF := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := a)
      (f := fun r => φ0 (t - r)) (f' := fun r => ψ (t - r))
      (fun r _ => phi_deriv t r) (hcont.intervalIntegrable _ _)
    simp only [sub_zero] at hF
    rw [← hF]
    have h2 := intervalIntegral.norm_integral_le_abs_integral_norm
      (a := (0 : ℝ)) (b := a) (f := fun r => ψ (t - r)) (μ := volume)
    rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc] at h2
    rw [abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h2
    rw [Real.norm_eq_abs] at h2
    calc ENNReal.ofReal |∫ r in (0 : ℝ)..a, ψ (t - r)|
        ≤ ENNReal.ofReal (∫ r in uIoc 0 a, ‖ψ (t - r)‖) := ENNReal.ofReal_le_ofReal h2
      _ = ∫⁻ r in uIoc 0 a, ENNReal.ofReal ‖ψ (t - r)‖ := by
          rw [ofReal_integral_eq_lintegral_ofReal]
          · exact ((hcont.norm.integrableOn_uIcc (a := 0) (b := a)).mono_set
              uIoc_subset_uIcc)
          · exact ae_of_all _ fun _ => norm_nonneg _
      _ ≤ ∫⁻ r in uIcc 0 a, ENNReal.ofReal |ψ (t - r)| :=
          lintegral_mono_set uIoc_subset_uIcc
  have hmeas : Measurable (Function.uncurry fun (t r : ℝ) => ENNReal.ofReal |ψ (t - r)|) := by
    apply Measurable.ennreal_ofReal
    exact (hψc.comp (continuous_fst.sub continuous_snd)).abs.measurable
  calc ∫⁻ t, ENNReal.ofReal |φ0 (t - a) - φ0 t|
      ≤ ∫⁻ t, ∫⁻ r in uIcc 0 a, ENNReal.ofReal |ψ (t - r)| := lintegral_mono hpt
    _ = ∫⁻ r in uIcc 0 a, ∫⁻ t, ENNReal.ofReal |ψ (t - r)| :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ r in uIcc 0 a, ∫⁻ t, ENNReal.ofReal |ψ t| := by
        congr 1; funext r
        exact lintegral_sub_right_eq_self (fun t => ENNReal.ofReal |ψ t|) r
    _ ≤ ∫⁻ r in uIcc 0 a, 1 := lintegral_mono fun r => abs_moment_le
    _ = ENNReal.ofReal |a| := by
        rw [setLIntegral_const, one_mul, Real.volume_interval, sub_zero]

/-- One-dimensional shift estimate: `|E G(ξ + a) - E G(ξ)| ≤ K |a|` for `|G| ≤ K`. -/
lemma shift1 (G : ℝ → ℝ) (hG : Measurable G) (K : ℝ) (hK : ∀ t, |G t| ≤ K) (a : ℝ) :
    |∫ t, G (t + a) ∂gaussianReal 0 1 - ∫ t, G t ∂gaussianReal 0 1| ≤ K * |a| := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hmap : ∫ t, G (t + a) ∂gaussianReal 0 1 = ∫ t, G t ∂gaussianReal a 1 := by
    rw [← integral_map (by fun_prop) hG.aestronglyMeasurable, gaussianReal_map_add_const,
      zero_add]
  rw [hmap, integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpa : ∀ t, gaussianPDFReal a 1 t = φ0 (t - a) := by
    intro t; simp [φ0, gaussianPDFReal_sub]
  simp_rw [hpa, smul_eq_mul]
  have hbdd : ∀ t, ‖G t‖ ≤ K := fun t => by rw [Real.norm_eq_abs]; exact hK t
  have hi1 : Integrable (fun t => φ0 (t - a) * G t) := by
    have : Integrable (fun t => φ0 (t - a)) :=
      (integrable_gaussianPDFReal a 1).congr (ae_of_all _ hpa)
    exact this.mul_bdd hG.aestronglyMeasurable (ae_of_all _ hbdd)
  have hi0 : Integrable (fun t => φ0 t * G t) :=
    (integrable_gaussianPDFReal 0 1).mul_bdd hG.aestronglyMeasurable (ae_of_all _ hbdd)
  rw [← integral_sub hi1 hi0]
  have hD : Integrable (fun t => |φ0 (t - a) - φ0 t|) := by
    have h1 : Integrable (fun t => φ0 (t - a)) :=
      (integrable_gaussianPDFReal a 1).congr (ae_of_all _ hpa)
    exact (h1.sub (integrable_gaussianPDFReal 0 1)).abs
  calc |∫ t, (φ0 (t - a) * G t - φ0 t * G t)|
      ≤ ∫ t, |φ0 (t - a) * G t - φ0 t * G t| := abs_integral_le_integral_abs
    _ ≤ ∫ t, K * |φ0 (t - a) - φ0 t| := by
        apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hD.const_mul K)
        refine ae_of_all _ fun t => ?_
        show |φ0 (t - a) * G t - φ0 t * G t| ≤ K * |φ0 (t - a) - φ0 t|
        rw [← sub_mul, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hK t) (abs_nonneg _)
    _ = K * ∫ t, |φ0 (t - a) - φ0 t| := integral_const_mul _ _
    _ ≤ K * |a| := by
        apply mul_le_mul_of_nonneg_left _ hK0
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _)
          hD.aestronglyMeasurable]
        rw [← ENNReal.toReal_ofReal (abs_nonneg a)]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (shift_L1 a)

end A2


open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace A2

/-- product standard Gaussian on `Fin d → ℝ` -/
noncomputable abbrev Γ (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ => gaussianReal 0 1

lemma int_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (H : α → ℝ) (hH : Measurable H) (K : ℝ) (hK : ∀ z, |H z| ≤ K) : Integrable H μ :=
  Integrable.of_bound hH.aestronglyMeasurable K (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs]; exact hK z)

lemma insertNth_shift {n : ℕ} (i : Fin (n + 1)) (t a : ℝ) (w : Fin n → ℝ) :
    (Fin.insertNth i t w : Fin (n + 1) → ℝ) + Pi.single i a = Fin.insertNth i (t + a) w := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
  · simp
  · simp [(Fin.succAbove_ne i k)]

/-- shifting a single coordinate of the product Gaussian -/
lemma shiftCoord {d : ℕ} (H : (Fin d → ℝ) → ℝ) (hH : Measurable H) (K : ℝ)
    (hK : ∀ z, |H z| ≤ K) (i : Fin d) (a : ℝ) :
    |∫ z, H (z + Pi.single i a) ∂Γ d - ∫ z, H z ∂Γ d| ≤ K * |a| := by
  cases d with
  | zero => exact i.elim0
  | succ n =>
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) i).symm
  set ν := (gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hsh : Measurable fun z : Fin (n + 1) → ℝ => H (z + Pi.single i a) :=
    hH.comp (measurable_id.add_const _)
  have hΓ : Γ (n + 1) = Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 1 := rfl
  have e1 : ∫ z, H (z + Pi.single i a) ∂Γ (n + 1)
      = ∫ p, H (Fin.insertNth i (p.1 + a) p.2) ∂ν := by
    rw [hΓ]
    refine (hmp.integral_comp' (fun z => H (z + Pi.single i a))).symm.trans ?_
    congr 1; funext p
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    simp [insertNth_shift]
  have e0 : ∫ z, H z ∂Γ (n + 1) = ∫ p, H (Fin.insertNth i p.1 p.2) ∂ν := by
    rw [hΓ]
    refine (hmp.integral_comp' H).symm.trans ?_
    congr 1
  have hins : Measurable fun p : ℝ × (Fin n → ℝ) => (Fin.insertNth i p.1 p.2 : Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm.measurable
  have hm1 : Measurable fun p : ℝ × (Fin n → ℝ) => H (Fin.insertNth i (p.1 + a) p.2) :=
    hH.comp (hins.comp (measurable_fst.add_const a |>.prodMk measurable_snd))
  have hm0 : Measurable fun p : ℝ × (Fin n → ℝ) => H (Fin.insertNth i p.1 p.2) := hH.comp hins
  have hi1 := int_bdd ν _ hm1 K (fun p => hK _)
  have hi0 := int_bdd ν _ hm0 K (fun p => hK _)
  rw [e1, e0, integral_prod_symm _ hi1, integral_prod_symm _ hi0,
    ← integral_sub hi1.integral_prod_right hi0.integral_prod_right]
  have hpt : ∀ w : Fin n → ℝ, ‖∫ t, H (Fin.insertNth i (t + a) w) ∂gaussianReal 0 1
      - ∫ t, H (Fin.insertNth i t w) ∂gaussianReal 0 1‖ ≤ K * |a| := by
    intro w
    rw [Real.norm_eq_abs]
    exact shift1 (fun t => H (Fin.insertNth i t w))
      (hm0.comp (measurable_id.prodMk measurable_const)) K (fun t => hK _) a
  have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin n => gaussianReal 0 1)
    (ae_of_all _ hpt)
  simpa using this

/-- shifting the product Gaussian by a vector `v`: `|E H(ζ+v) - E H(ζ)| ≤ K ∑ |vᵢ|` -/
lemma shiftVec {d : ℕ} (K : ℝ) (v : Fin d → ℝ) :
    ∀ H : (Fin d → ℝ) → ℝ, Measurable H → (∀ z, |H z| ≤ K) →
      |∫ z, H (z + v) ∂Γ d - ∫ z, H z ∂Γ d| ≤ K * ∑ i, |v i| := by
  suffices h : ∀ s : Finset (Fin d), ∀ H : (Fin d → ℝ) → ℝ, Measurable H → (∀ z, |H z| ≤ K) →
      |∫ z, H (z + ∑ i ∈ s, Pi.single i (v i)) ∂Γ d - ∫ z, H z ∂Γ d| ≤ K * ∑ i ∈ s, |v i| by
    intro H hH hK
    have := h Finset.univ H hH hK
    rwa [Finset.univ_sum_single] at this
  intro s
  induction s using Finset.induction_on with
  | empty => intro H _ _; simp
  | insert i s hi ih =>
    intro H hH hK
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    set w := ∑ j ∈ s, Pi.single j (v j)
    have h1 := shiftCoord (fun z => H (z + w)) (hH.comp (measurable_id.add_const _)) K
      (fun z => hK _) i (v i)
    have h2 := ih H hH hK
    have e : ∀ z : Fin d → ℝ, z + (Pi.single i (v i) + w) = z + Pi.single i (v i) + w := by
      intro z; abel
    simp_rw [e]
    calc |∫ z, H (z + Pi.single i (v i) + w) ∂Γ d - ∫ z, H z ∂Γ d|
        = |(∫ z, H (z + Pi.single i (v i) + w) ∂Γ d - ∫ z, H (z + w) ∂Γ d)
            + (∫ z, H (z + w) ∂Γ d - ∫ z, H z ∂Γ d)| := by congr 1; ring
      _ ≤ |∫ z, H (z + Pi.single i (v i) + w) ∂Γ d - ∫ z, H (z + w) ∂Γ d|
            + |∫ z, H (z + w) ∂Γ d - ∫ z, H z ∂Γ d| := abs_add_le _ _
      _ ≤ K * |v i| + K * ∑ j ∈ s, |v j| := add_le_add h1 h2
      _ = K * (|v i| + ∑ j ∈ s, |v j|) := by ring

end A2


open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace A2
open GPhNGIDiffusion.EMError Matrix

variable {d : ℕ}

/-! ### operator norms -/

lemma mv_clm (A : Matrix (Fin d) (Fin d) ℝ) (v : E d) :
    mv A v = Matrix.toEuclideanCLM (𝕜 := ℝ) A v := rfl

lemma opNorm_bdd (A : Matrix (Fin d) (Fin d) ℝ) :
    BddAbove {r : ℝ | ∃ u : E d, ‖u‖ = 1 ∧ r = ‖mv A u‖} := by
  refine ⟨‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖, ?_⟩
  rintro r ⟨u, hu, rfl⟩
  have := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm u
  rw [hu, mul_one] at this
  rw [mv_clm]; exact this

lemma opNorm_nonneg' (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ opNorm A :=
  Real.sSup_nonneg (by rintro r ⟨u, -, rfl⟩; exact norm_nonneg _)

lemma le_opNorm' (A : Matrix (Fin d) (Fin d) ℝ) (v : E d) : ‖mv A v‖ ≤ opNorm A * ‖v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [mv_clm, map_zero]; simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  set u : E d := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ hn.ne'
  have h1 : ‖mv A u‖ ≤ opNorm A := le_csSup (opNorm_bdd A) ⟨u, hu, rfl⟩
  have h2 : mv A v = ‖v‖ • mv A u := by
    simp only [mv_clm, u, map_smul, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [h2, norm_smul, norm_norm, mul_comm]
  exact mul_le_mul_of_nonneg_right h1 hn.le

lemma one_le_opNorm (M : Model d) (hd : 0 < d) : 1 ≤ opNorm M.σ⁻¹ * opNorm M.σ := by
  set u : E d := EuclideanSpace.single ⟨0, hd⟩ 1
  have hu : ‖u‖ = 1 := by simp [u]
  have hinv : M.σ⁻¹ * M.σ = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (sigma_det_ne M))
  have h1 : u = mv M.σ⁻¹ (mv M.σ u) := by rw [mv_mv, hinv, mv_one]
  calc (1 : ℝ) = ‖u‖ := hu.symm
    _ = ‖mv M.σ⁻¹ (mv M.σ u)‖ := by rw [← h1]
    _ ≤ opNorm M.σ⁻¹ * ‖mv M.σ u‖ := le_opNorm' _ _
    _ ≤ opNorm M.σ⁻¹ * (opNorm M.σ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (le_opNorm' _ _) (opNorm_nonneg' _)
    _ = opNorm M.σ⁻¹ * opNorm M.σ := by rw [hu, mul_one]

/-! ### Lipschitz property of the drift with constant `C_op` -/

lemma drift_sub' (M : Model d) (y z : E d) :
    M.drift y - M.drift z = -mv M.R (y - z) + (max 0 (∑ i, y i) - max 0 (∑ i, z i)) •
      WithLp.toLp 2 ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ M.p) := by
  ext i
  simp only [Model.drift, mv, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
    WithLp.ofLp_sub, Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

lemma mv_rank_one (M : Model d) (v : E d) :
    mv ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) * Matrix.of (fun i _ => M.p i)) v =
      (∑ i, v i) • WithLp.toLp 2 ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ M.p) := by
  have h : Matrix.of (fun i (_ : Fin d) => M.p i) *ᵥ WithLp.ofLp v = (∑ i, v i) • M.p := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  simp only [mv, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul]
  rfl

lemma drift_lip_Cop (M : Model d) (y z : E d) :
    ‖M.drift y - M.drift z‖ ≤ M.Cop * ‖y - z‖ := by
  set W : E d := WithLp.toLp 2 ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ M.p)
  rw [drift_sub']
  have h1 : |max 0 (∑ i, y i) - max 0 (∑ i, z i)| ≤ |∑ i, (y - z) i| := by
    have : ∑ i, (y - z) i = ∑ i, y i - ∑ i, z i := by
      rw [← Finset.sum_sub_distrib]; rfl
    rw [this, max_comm 0 (∑ i, y i), max_comm 0 (∑ i, z i)]
    exact abs_max_sub_max_le_abs _ _ _
  have h2 : |∑ i, (y - z) i| * ‖W‖ ≤
      opNorm ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) * Matrix.of (fun i _ => M.p i))
        * ‖y - z‖ := by
    have := le_opNorm' ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) *
      Matrix.of (fun i _ => M.p i)) (y - z)
    rw [mv_rank_one, norm_smul, Real.norm_eq_abs] at this
    exact this
  calc ‖-mv M.R (y - z) + (max 0 (∑ i, y i) - max 0 (∑ i, z i)) • W‖
      ≤ ‖mv M.R (y - z)‖ + |max 0 (∑ i, y i) - max 0 (∑ i, z i)| * ‖W‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_smul, Real.norm_eq_abs]
    _ ≤ opNorm M.R * ‖y - z‖ + |∑ i, (y - z) i| * ‖W‖ := by
        gcongr
        exact le_opNorm' _ _
    _ ≤ opNorm M.R * ‖y - z‖ + opNorm ((M.R - M.α • (1 : Matrix (Fin d) (Fin d) ℝ)) *
          Matrix.of (fun i _ => M.p i)) * ‖y - z‖ := by gcongr
    _ = M.Cop * ‖y - z‖ := by rw [Model.Cop]; ring

lemma Cop_nonneg (M : Model d) : 0 ≤ M.Cop := add_nonneg (opNorm_nonneg' _) (opNorm_nonneg' _)

lemma mean_lip (M : Model d) (η : ℝ) (hη : 0 < η) (x y : E d) :
    ‖(x + η • M.drift x) - (y + η • M.drift y)‖ ≤ (1 + M.Cop * η) * ‖x - y‖ := by
  have e : (x + η • M.drift x) - (y + η • M.drift y) = (x - y) + η • (M.drift x - M.drift y) := by
    rw [smul_sub]; abel
  rw [e]
  calc ‖(x - y) + η • (M.drift x - M.drift y)‖
      ≤ ‖x - y‖ + η * ‖M.drift x - M.drift y‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη]
    _ ≤ ‖x - y‖ + η * (M.Cop * ‖x - y‖) := by gcongr; exact drift_lip_Cop M x y
    _ = (1 + M.Cop * η) * ‖x - y‖ := by ring

/-! ### Gaussian shift on the Euclidean space -/

lemma stdG_shift (h : E d → ℝ) (hh : Measurable h) (K : ℝ) (hK : ∀ z, |h z| ≤ K) (u : E d) :
    |∫ ξ, h (ξ + u) ∂stdGaussian (E d) - ∫ ξ, h ξ ∂stdGaussian (E d)| ≤ K * ∑ i, |u i| := by
  have hm : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → E d) := (PiLp.continuous_toLp 2 _).measurable
  rw [← map_pi_eq_stdGaussian]
  have e1 : ∫ ξ, h (ξ + u) ∂((Measure.pi fun _ : Fin d => gaussianReal 0 1).map (WithLp.toLp 2))
      = ∫ ζ, h (WithLp.toLp 2 ζ + u) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
    integral_map hm.aemeasurable (hh.comp (measurable_id.add_const u)).aestronglyMeasurable
  have e0 : ∫ ξ, h ξ ∂((Measure.pi fun _ : Fin d => gaussianReal 0 1).map (WithLp.toLp 2))
      = ∫ ζ, h (WithLp.toLp 2 ζ) ∂(Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
    integral_map hm.aemeasurable hh.aestronglyMeasurable
  rw [e1, e0]
  have e : ∀ ζ : Fin d → ℝ, WithLp.toLp 2 ζ + u = WithLp.toLp 2 (ζ + WithLp.ofLp u) := by
    intro ζ; rfl
  simp_rw [e]
  have := shiftVec K (WithLp.ofLp u) (fun ζ => h (WithLp.toLp 2 ζ)) (hh.comp hm) (fun ζ => hK _)
  exact this

lemma sum_abs_le (u : E d) : ∑ i, |u i| ≤ Real.sqrt d * ‖u‖ := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => |u i|)
  simp only [Finset.card_univ, Fintype.card_fin, sq_abs] at h1
  have h2 : ∑ i, u i ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp
  rw [h2] at h1
  rw [show Real.sqrt d * ‖u‖ = Real.sqrt (d * ‖u‖ ^ 2) by
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (norm_nonneg _)]]
  exact Real.le_sqrt_of_sq_le h1

end A2


open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace A2
open GPhNGIDiffusion.EMError Matrix

/-! ### absolute continuity of the Gaussian step -/

lemma Γ_ac : ∀ d : ℕ, Γ d ≪ (volume : Measure (Fin d → ℝ))
  | 0 => by
    have h1 : Γ 0 = Measure.dirac isEmptyElim := Measure.pi_of_empty _ _
    have h2 : (volume : Measure (Fin 0 → ℝ)) = Measure.dirac isEmptyElim := by
      rw [volume_pi]; exact Measure.pi_of_empty _ _
    rw [h1, h2]
  | n + 1 => by
    have hΓ := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 1) 0
    have hV := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have e1 : Γ (n + 1) = (((gaussianReal 0 1).prod (Γ n))).map
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm := by
      rw [← hΓ.map_eq, Measure.map_map (MeasurableEquiv.measurable _)
        (MeasurableEquiv.measurable _)]
      simp
    have e2 : (volume : Measure (Fin (n + 1) → ℝ)) = (volume : Measure (ℝ × (Fin n → ℝ))).map
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm := by
      rw [← hV.map_eq, Measure.map_map (MeasurableEquiv.measurable _)
        (MeasurableEquiv.measurable _)]
      simp
    rw [e1, e2]
    refine Measure.AbsolutelyContinuous.map ?_ (MeasurableEquiv.measurable _)
    rw [Measure.volume_eq_prod]
    exact (gaussianReal_absolutelyContinuous 0 one_ne_zero).prod (Γ_ac n)

variable {d : ℕ}

lemma stdG_ac : stdGaussian (E d) ≪ volume := by
  rw [← map_pi_eq_stdGaussian, ← (PiLp.volume_preserving_toLp (Fin d)).map_eq]
  exact (Γ_ac d).map (PiLp.continuous_toLp 2 _).measurable

lemma emStep_ac (M : Model d) (b : E d → E d) (hb : Continuous b) (η : ℝ) (hη : 0 < η)
    (x : E d) : emStep b M.σ η x ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
  have hc : Continuous (emMap b M.σ η x) :=
    (emMap_cont b hb M.σ η).comp (Continuous.prodMk_right x)
  rw [emStep_eq, Measure.map_apply hc.measurable hN]
  apply stdG_ac
  set m : E d := x + η • b x
  set Lin : E d →L[ℝ] E d := (Real.sqrt η)⁻¹ • Matrix.toEuclideanCLM (𝕜 := ℝ) M.σ⁻¹
  have hs : Real.sqrt η ≠ 0 := (Real.sqrt_pos.2 hη).ne'
  have hinv : M.σ⁻¹ * M.σ = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (sigma_det_ne M))
  have hsub : emMap b M.σ η x ⁻¹' N ⊆ Lin '' ((fun w => w + -m) '' N) := by
    intro z hz
    refine ⟨emMap b M.σ η x z + -m, ⟨_, hz, rfl⟩, ?_⟩
    have : emMap b M.σ η x z + -m = Real.sqrt η • mv M.σ z := by
      simp only [emMap, m]; abel
    rw [this]
    simp only [Lin, _root_.smul_apply, map_smul, ← mv_clm, mv_mv, hinv, mv_one,
      smul_smul, mul_inv_cancel₀ hs, one_smul]
  apply measure_mono_null hsub
  rw [Measure.addHaar_image_continuousLinearMap, image_add_right, measure_preimage_add_right]
  simp [hN0]

/-! ### the gradient bound in Lipschitz form -/

theorem lip_main (M : Model d) (η : ℝ) (hη : 0 < η) :
    ∀ (f : EthierKurtz.SDEState d → ℝ) (K : ℝ), Measurable f → (∃ K' : ℝ, ∀ x, |f x| ≤ K') →
      (∀ᵐ x ∂volume, |f x| ≤ K) → ∀ x y,
        |emOp M.drift M.σ η f x - emOp M.drift M.σ η f y| ≤
          K * (1 + M.Cop * η) * opNorm M.σ⁻¹ ^ 2 * opNorm M.σ * η ^ (-(1 / 2 : ℝ))
            * Real.sqrt d * ‖x - y‖ := by
  intro f K hf _ hae x y
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have : x = y := Subsingleton.elim x y
    subst this; simp
  have hK0 : 0 ≤ K := by
    obtain ⟨z, hz⟩ := hae.exists
    exact (abs_nonneg _).trans hz
  have hb := drift_cont M
  -- clipped version of `f`
  set g : E d → ℝ := fun z => max (-K) (min K (f z)) with hg
  have hgm : Measurable g := measurable_const.max (measurable_const.min hf)
  have hgK : ∀ z, |g z| ≤ K := by
    intro z; rw [abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  have hfg : f =ᵐ[volume] g := by
    filter_upwards [hae] with z hz
    rw [abs_le] at hz
    simp only [hg]
    rw [min_eq_right hz.2, max_eq_right hz.1]
  have hop : ∀ z, emOp M.drift M.σ η f z = ∫ ξ, g (emMap M.drift M.σ η z ξ) ∂stdGaussian (E d) := by
    intro z
    have hc : Continuous (emMap M.drift M.σ η z) :=
      (emMap_cont _ hb M.σ η).comp (Continuous.prodMk_right z)
    rw [emOp, integral_congr_ae ((emStep_ac M M.drift hb η hη z).ae_le hfg), emStep_eq,
      integral_map hc.aemeasurable hgm.aestronglyMeasurable]
  -- the shift vector
  set mx : E d := x + η • M.drift x
  set my : E d := y + η • M.drift y
  set u : E d := mv M.σ⁻¹ ((Real.sqrt η)⁻¹ • (mx - my))
  have hs : Real.sqrt η ≠ 0 := (Real.sqrt_pos.2 hη).ne'
  have hshift : ∀ ξ, emMap M.drift M.σ η x ξ = emMap M.drift M.σ η y (ξ + u) := by
    intro ξ
    have h1 : Real.sqrt η • mv M.σ u = mx - my := by
      simp only [u, mv_mv, sigma_mul_inv, mv_one, smul_smul, mul_inv_cancel₀ hs, one_smul]
    have h2 : mv M.σ (ξ + u) = mv M.σ ξ + mv M.σ u := by
      simp only [mv_clm, map_add]
    simp only [emMap]
    rw [h2, smul_add, h1]
    simp only [mx, my]; abel
  have hhm : Measurable fun ξ => g (emMap M.drift M.σ η y ξ) :=
    hgm.comp ((emMap_cont _ hb M.σ η).comp (Continuous.prodMk_right y)).measurable
  rw [hop, hop]
  simp_rw [hshift]
  have hmain := stdG_shift (fun ξ => g (emMap M.drift M.σ η y ξ)) hhm K (fun ξ => hgK _) u
  refine hmain.trans ?_
  -- estimate `∑ |uᵢ|`
  have hu : ‖u‖ ≤ opNorm M.σ⁻¹ * ((Real.sqrt η)⁻¹ * ((1 + M.Cop * η) * ‖x - y‖)) := by
    refine (le_opNorm' _ _).trans (mul_le_mul_of_nonneg_left ?_ (opNorm_nonneg' _))
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 hη)]
    exact mul_le_mul_of_nonneg_left (mean_lip M η hη x y) (by positivity)
  have hrp : η ^ (-(1 / 2 : ℝ)) = (Real.sqrt η)⁻¹ := by
    rw [Real.rpow_neg hη.le, Real.sqrt_eq_rpow]
  have h1 := one_le_opNorm M hd
  have hA := opNorm_nonneg' M.σ⁻¹
  have hB : 0 ≤ 1 + M.Cop * η := by have := Cop_nonneg M; positivity
  have hC : 0 ≤ (Real.sqrt η)⁻¹ := by positivity
  have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  have hxy : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hAA : opNorm M.σ⁻¹ ≤ opNorm M.σ⁻¹ ^ 2 * opNorm M.σ := by nlinarith
  rw [hrp]
  calc K * ∑ i, |u i| ≤ K * (Real.sqrt d * ‖u‖) :=
        mul_le_mul_of_nonneg_left (sum_abs_le u) hK0
    _ ≤ K * (Real.sqrt d * (opNorm M.σ⁻¹ * ((Real.sqrt η)⁻¹ * ((1 + M.Cop * η) * ‖x - y‖)))) := by
        gcongr
    _ = K * (1 + M.Cop * η) * opNorm M.σ⁻¹ * (Real.sqrt η)⁻¹ * Real.sqrt d * ‖x - y‖ := by ring
    _ ≤ K * (1 + M.Cop * η) * (opNorm M.σ⁻¹ ^ 2 * opNorm M.σ) * (Real.sqrt η)⁻¹
          * Real.sqrt d * ‖x - y‖ := by gcongr
    _ = _ := by ring

end A2

open GPhNGIDiffusion.EMError in
theorem solution {d : ℕ} (M : Model d) (η : ℝ) (hη : 0 < η) :
    ∀ (f : EthierKurtz.SDEState d → ℝ) (K : ℝ), Measurable f → (∃ K' : ℝ, ∀ x, |f x| ≤ K') →
      (∀ᵐ x ∂volume, |f x| ≤ K) → ∀ x y,
        |emOp M.drift M.σ η f x - emOp M.drift M.σ η f y| ≤
          K * (1 + M.Cop * η) * opNorm M.σ⁻¹ ^ 2 * opNorm M.σ * η ^ (-(1 / 2 : ℝ))
            * Real.sqrt d * ‖x - y‖ :=
  A2.lip_main M η hη
