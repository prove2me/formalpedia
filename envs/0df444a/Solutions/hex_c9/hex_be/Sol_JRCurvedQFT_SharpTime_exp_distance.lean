-- Prove2me | solution 1 for JRCurvedQFT.SharpTime.exp_distance
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:09:37.040053+00:00
-- url     : https://prove2.me/submissions/712826a3-19d4-46a5-8ad2-f4dc5296ce78

import Mathlib
import Definitions.hex_55.hex_0f.Def_JRCurvedQFT_SharpTime_IsRiemannianVolume
import Definitions.hex_f4.hex_4b.Def_JRCurvedQFT_SharpTime_IsGaussianField
import Definitions.hex_a9.hex_2e.Def_JRCurvedQFT_SharpTime_expVec

open scoped Manifold ContDiff ENNReal Topology
open Bundle MeasureTheory

open ProbabilityTheory JRCurvedQFT.SharpTime


lemma gauss_cos (v : NNReal) : ∫ x, Real.cos x ∂(gaussianReal 0 v) = Real.exp (-(v:ℝ)/2) := by
  have h := charFun_gaussianReal (μ := 0) (v := v) 1
  unfold charFun at h
  have hint : Integrable (fun x : ℝ => Complex.exp (↑(inner ℝ x (1:ℝ)) * Complex.I)) (gaussianReal 0 v) := by
    refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun x => ?_)
    · exact (by fun_prop : Continuous fun x : ℝ => Complex.exp (↑(inner ℝ x (1:ℝ)) * Complex.I)).aestronglyMeasurable
    · simp [Complex.norm_exp_ofReal_mul_I]
  have h2 := congrArg Complex.re h
  rw [← RCLike.re_to_complex, ← integral_re hint] at h2
  have : (Complex.exp (↑(1:ℝ) * ↑(0:ℝ) * Complex.I - ↑(↑v:ℝ) * (↑(1:ℝ):ℂ) ^ 2 / 2)) = ((Real.exp (-(v:ℝ)/2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; push_cast; congr 1; ring
  rw [this, Complex.ofReal_re] at h2
  rw [← h2]
  congr 1; ext x
  simp [Complex.exp_ofReal_mul_I_re]

lemma norm_sub_exp_sq (x y : ℝ) :
    ‖Complex.exp (↑x * Complex.I) - Complex.exp (↑y * Complex.I)‖ ^ 2 = 2 - 2 * Real.cos (x - y) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [Real.cos_sub]
  nlinarith [Real.sin_sq_add_cos_sq x, Real.sin_sq_add_cos_sq y]

lemma isH_sub {d : ℕ} {M : Type} [EMetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)]
    [MeasurableSpace M] (μ : Measure M) (m : ℝ) (h k : (M → ℝ) → ℝ)
    (hh : JRCurvedQFT.SharpTime.IsHminus1 (d := d) μ m h)
    (hk : JRCurvedQFT.SharpTime.IsHminus1 (d := d) μ m k) :
    JRCurvedQFT.SharpTime.IsHminus1 (d := d) μ m (h - k) := by
  refine ⟨fun a u v hu hv => ?_, ?_⟩
  · simp only [Pi.sub_apply]
    rw [hh.1 a u v hu hv, hk.1 a u v hu hv]; ring
  · refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.2 ⟨hh.2, hk.2⟩)
    unfold JRCurvedQFT.SharpTime.negSobolevNorm
    refine iSup_le fun u => iSup_le fun hu => ?_
    calc ENNReal.ofReal |(h - k) u| ≤ ENNReal.ofReal (|h u| + |k u|) := by
          apply ENNReal.ofReal_le_ofReal
          simpa using abs_sub (h u) (k u)
      _ = ENNReal.ofReal |h u| + ENNReal.ofReal |k u| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
      _ ≤ _ := add_le_add (le_iSup₂ (f := fun (u : M → ℝ) (_ : JRCurvedQFT.SharpTime.IsTestFunction (d := d) u ∧ JRCurvedQFT.SharpTime.formEnergy (d := d) μ m u ≤ 1) => ENNReal.ofReal |h u|) u hu) (le_iSup₂ (f := fun (u : M → ℝ) (_ : JRCurvedQFT.SharpTime.IsTestFunction (d := d) u ∧ JRCurvedQFT.SharpTime.formEnergy (d := d) μ m u ≤ 1) => ENNReal.ofReal |k u|) u hu)

theorem solution {d : ℕ} {M : Type} [EMetricSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) ∞ (EuclideanSpace ℝ (Fin d))
      (fun (x : M) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x)]
    [IsRiemannianManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) M] [CompleteSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) (hμ : IsRiemannianVolume (d := d) μ)
    (m : ℝ) (hm : 0 < m) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Φ : ((M → ℝ) → ℝ) → Ω → ℝ) (hΦ : IsGaussianField (d := d) μ m P Φ)
    (h k : (M → ℝ) → ℝ) (hh : IsHminus1 (d := d) μ m h) (hk : IsHminus1 (d := d) μ m k) :
    ‖expVec P Φ h - expVec P Φ k‖ ^ 2
      = 2 * (1 - Real.exp (-((negSobolevNorm (d := d) μ m (h - k)).toReal ^ 2 / 2))) := by
  have hZ := isH_sub (d := d) μ m h k hh hk
  have hX := hΦ.1 h hh
  have hY := hΦ.1 k hk
  have hZ' := hΦ.1 (h - k) hZ
  have hlin : Φ (h - k) =ᵐ[P] fun w => Φ h w - Φ k w := by
    have := hΦ.2 (-1) k h hk hh
    have e : ((-1 : ℝ) • k + h) = h - k := by funext f; simp [sub_eq_neg_add]
    rw [e] at this
    filter_upwards [this] with w hw
    rw [hw]; ring
  have hmX : AEStronglyMeasurable (fun w => Complex.exp (↑(Φ h w) * Complex.I)) P :=
    ((by fun_prop : Continuous fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)).measurable.comp hX.1).aestronglyMeasurable
  have hmY : AEStronglyMeasurable (fun w => Complex.exp (↑(Φ k w) * Complex.I)) P :=
    ((by fun_prop : Continuous fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)).measurable.comp hY.1).aestronglyMeasurable
  have hbd : ∀ (Z : Ω → ℝ) (hm : AEStronglyMeasurable (fun w => Complex.exp (↑(Z w) * Complex.I)) P),
      MemLp (fun w => Complex.exp (↑(Z w) * Complex.I)) 2 P := fun Z hm =>
    MemLp.of_bound hm 1 (ae_of_all _ fun w => le_of_eq (Complex.norm_exp_ofReal_mul_I _))
  have eX : expVec P Φ h = (hbd (Φ h) hmX).toLp _ := by unfold expVec; rw [dif_pos hmX]
  have eY : expVec P Φ k = (hbd (Φ k) hmY).toLp _ := by unfold expVec; rw [dif_pos hmY]
  have hsq : ‖expVec P Φ h - expVec P Φ k‖ ^ 2 = ∫ w, (2 - 2 * Real.cos (Φ h w - Φ k w)) ∂P := by
    have h1 : inner ℂ (expVec P Φ h - expVec P Φ k) (expVec P Φ h - expVec P Φ k)
        = ((‖expVec P Φ h - expVec P Φ k‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [L2.inner_def] at h1
    have h2 : ∀ᵐ w ∂P, inner ℂ ((expVec P Φ h - expVec P Φ k : Lp ℂ 2 P) w) ((expVec P Φ h - expVec P Φ k : Lp ℂ 2 P) w)
        = (((2 - 2 * Real.cos (Φ h w - Φ k w) : ℝ)) : ℂ) := by
      have a1 := Lp.coeFn_sub (expVec P Φ h) (expVec P Φ k)
      have a2 : (expVec P Φ h : Ω → ℂ) =ᵐ[P] fun w => Complex.exp (↑(Φ h w) * Complex.I) := by
        rw [eX]; exact MemLp.coeFn_toLp _
      have a3 : (expVec P Φ k : Ω → ℂ) =ᵐ[P] fun w => Complex.exp (↑(Φ k w) * Complex.I) := by
        rw [eY]; exact MemLp.coeFn_toLp _
      filter_upwards [a1, a2, a3] with w b1 b2 b3
      rw [b1]; simp only [Pi.sub_apply]; rw [b2, b3, inner_self_eq_norm_sq_to_K]
      have := norm_sub_exp_sq (Φ h w) (Φ k w)
      rw [← this]; norm_cast
    rw [integral_congr_ae h2] at h1
    have hI : (∫ w, (((2 - 2 * Real.cos (Φ h w - Φ k w) : ℝ)) : ℂ) ∂P)
        = ((∫ w, (2 - 2 * Real.cos (Φ h w - Φ k w)) ∂P : ℝ) : ℂ) := integral_ofReal
    rw [hI] at h1
    exact (Complex.ofReal_injective h1).symm
  rw [hsq]
  have hc : ∫ w, Real.cos (Φ h w - Φ k w) ∂P
      = Real.exp (-((negSobolevNorm (d := d) μ m (h - k)).toReal ^ 2 / 2)) := by
    rw [← integral_congr_ae (f := fun w => Real.cos (Φ (h - k) w)) (hlin.mono fun w hw => by simp only [hw])]
    have hmap : ∫ w, Real.cos (Φ (h - k) w) ∂P = ∫ x, Real.cos x ∂(P.map (Φ (h - k))) :=
      (integral_map hZ'.1.aemeasurable (Real.continuous_cos.aestronglyMeasurable)).symm
    rw [hmap, hZ'.2, gauss_cos]
    congr 1
    have : (((negSobolevNorm (d := d) μ m (h - k)).toNNReal ^ 2 : NNReal) : ℝ)
        = (negSobolevNorm (d := d) μ m (h - k)).toReal ^ 2 := by
      simp [ENNReal.toReal]
    rw [this]; ring
  have hcint : Integrable (fun w => Real.cos (Φ h w - Φ k w)) P := by
    refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun w => ?_)
    · exact (Real.continuous_cos.measurable.comp (hX.1.sub hY.1)).aestronglyMeasurable
    · simpa using Real.abs_cos_le_one _
  rw [integral_sub (integrable_const _) (hcint.const_mul 2), integral_const_mul, hc]
  simp
  ring
