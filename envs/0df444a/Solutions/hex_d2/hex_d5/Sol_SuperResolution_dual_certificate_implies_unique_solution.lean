-- Prove2me | solution 1 for SuperResolution.dual_certificate_implies_unique_solution
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:40:44.651532+00:00
-- url     : https://prove2.me/submissions/9106a533-a4f3-41ec-a858-456f606c154c

import Mathlib
import Definitions.hex_18.hex_69.Def_SuperResolution_Basic

open MeasureTheory

namespace SuperResolution

theorem _root_.solution (fc : ℕ) (T : Finset UnitAddCircle)
    (a : UnitAddCircle → ℂ) (ha : ∀ t ∈ T, a t ≠ 0)
    (hcert : ∀ v : UnitAddCircle → ℂ, (∀ t ∈ T, ‖v t‖ = 1) →
      ∃ c : ℤ → ℂ, (∀ t ∈ T, trigPoly fc c t = v t) ∧ ∀ t, t ∉ T → ‖trigPoly fc c t‖ < 1) :
    IsUniqueTVSolution fc (atomicMeasure T a) := by
  classical
  have zeroTV {X : Type} [MeasurableSpace X] (μ : ComplexMeasure X) (hμ : μ ≠ 0) :
      0 < tvNorm μ := by
    apply pos_iff_ne_zero.mpr
    intro h
    exact hμ (VectorMeasure.variation_eq_zero.mp (Measure.measure_univ_eq_zero.mp h))
  intro ν hdata hne
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simpa [atomicMeasure, tvNorm] using zeroTV ν (by simpa [atomicMeasure] using hne)
  let v := fun t => (starRingEnd ℂ) (a t) / (‖a t‖ : ℂ)
  have unit (t) (ht : t ∈ T) : ‖v t‖ = 1 := by
    simp [v, ha t ht]
  obtain ⟨c, hc, hstrict⟩ := hcert v unit
  have hglobal (t) : ‖trigPoly fc c t‖ ≤ 1 := by
    by_cases ht : t ∈ T
    · rw [hc t ht, unit t ht]
    · exact (hstrict t ht).le
  let μ := atomicMeasure T a
  let B := ContinuousLinearMap.mul ℝ ℂ
  have htv : tvNorm μ ≤ ∑ i ∈ T, ‖a i‖ₑ := by
    have h := VectorMeasure.variation_finsetSum_le T (fun i => VectorMeasure.dirac i (a i))
    simpa [tvNorm, μ, atomicMeasure, Measure.finsetSum_apply, VectorMeasure.variation_dirac] using
      (Measure.le_iff.mp h Set.univ MeasurableSet.univ)
  have : IsFiniteMeasure μ.variation := ⟨htv.trans_lt (by simp [ENNReal.sum_lt_top])⟩
  by_contra! hle
  have : IsFiniteMeasure ν.variation := ⟨hle.trans_lt (measure_lt_top μ.variation _)⟩
  have ct (d : ℤ → ℂ) : Continuous (trigPoly fc d) :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (fourier k).continuous
  have integ (m : ComplexMeasure UnitAddCircle) [IsFiniteMeasure m.variation] {f : UnitAddCircle → ℂ}
      (hf : Continuous f) : m.Integrable f := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have weight (m : ComplexMeasure UnitAddCircle) [IsFiniteMeasure m.variation] (z : ℂ)
      (f : UnitAddCircle → ℂ) (hf : Continuous f) :
      cIntegral m (fun x => z * f x) = z * cIntegral m f := by
    let C := B z
    change m.integral (fun x => C (f x)) B = C (m.integral f B)
    rw [VectorMeasure.integral_continuousLinearMap_comp (integ m hf),
      VectorMeasure.continuousLinearMap_apply_integral (integ m hf)]
    congr 1
    ext x y
    exact mul_assoc _ _ _
  have expand (m : ComplexMeasure UnitAddCircle) [IsFiniteMeasure m.variation] (d : ℤ → ℂ) :
      cIntegral m (trigPoly fc d) = ∑ k ∈ Finset.Icc (-(fc : ℤ)) fc, d k * fourierCoeff m (-k) := by
    unfold trigPoly cIntegral
    rw [VectorMeasure.integral_finsetSum (f := fun k t => d k * fourier k t) _ (fun k _ => integ m (continuous_const.mul (fourier k).continuous))]
    apply Finset.sum_congr rfl
    intro k _
    simpa only [fourierCoeff, neg_neg, cIntegral] using weight m (d k) (fourier k) (fourier k).continuous
  have eqint (d : ℤ → ℂ) : cIntegral ν (trigPoly fc d) = cIntegral μ (trigPoly fc d) := by
    rw [expand, expand]
    apply Finset.sum_congr rfl
    intro k hk
    rw [hdata (-k) (by simpa using abs_le.mpr (Finset.mem_Icc.mp hk))]
  have atoms {f : UnitAddCircle → ℂ} (hf : Continuous f) :
      cIntegral μ f = ∑ i ∈ T, f i * a i := by
    unfold cIntegral μ atomicMeasure
    rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun i _ => integ (VectorMeasure.dirac i (a i)) hf)]
    simp [VectorMeasure.integral_dirac]
  have aligned (i) (hi : i ∈ T) : trigPoly fc c i * a i = (‖a i‖ : ℂ) := by
    rw [hc i hi]
    dsimp [v]
    rw [div_mul_eq_mul_div, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp [ha i hi]
  have ev : cIntegral ν (trigPoly fc c) = ((∑ i ∈ T, ‖a i‖ : ℝ) : ℂ) := by
    rw [eqint, atoms (ct c), Complex.ofReal_sum]
    exact Finset.sum_congr rfl aligned
  have upper : (∑ i ∈ T, ‖a i‖ₑ) ≤ ∫⁻ t, ‖trigPoly fc c t‖ₑ ∂ν.variation := by
    have h := VectorMeasure.enorm_integral_le_lintegral_enorm (μ := ν) (B := B) (f := trigPoly fc c)
    change ‖cIntegral ν (trigPoly fc c)‖ₑ ≤ _ at h
    rw [ev, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg (a i))),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg (a i))] at h
    simpa [B, ← ofReal_norm, ContinuousLinearMap.opNorm_mul] using h
  have em (t) : ‖trigPoly fc c t‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hglobal t)
  have concentrated : ∀ᵐ t ∂ν.variation, t ∈ T := by
    rw [ae_iff]
    by_contra hpos
    have fin : ∫⁻ t, ‖trigPoly fc c t‖ₑ ∂ν.variation ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (lintegral_mono em)
    have strict := lintegral_strict_mono_of_ae_le_of_ae_lt_on (g := fun _ => 1)
      aemeasurable_const fin (Filter.Eventually.of_forall em) hpos
      (Filter.Eventually.of_forall (fun t (ht : t ∉ T) => by
        rw [← ofReal_norm, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _) |>.mpr (hstrict t ht)))
    exact (not_lt_of_ge ((hle.trans htv).trans upper)) (by simpa [tvNorm] using strict)
  have μconc : ∀ᵐ t ∂μ.variation, t ∈ T := by
    apply ae_mono (VectorMeasure.variation_finsetSum_le T (fun i => VectorMeasure.dirac i (a i)))
    change ∀ᵐ t ∂(∑ i ∈ T, (VectorMeasure.dirac i (a i)).variation), t ∈ T
    rw [ae_finsetSum_measure_iff]
    intro i hi
    rw [VectorMeasure.variation_dirac]
    exact Measure.ae_smul_measure (by simpa [ae_dirac_eq] using hi) _
  apply hne
  ext S hS
  let sign : UnitAddCircle → ℂ := fun t => if t ∈ S then 1 else -1
  obtain ⟨d, hd, _⟩ := hcert sign (fun t _ => by by_cases h : t ∈ S <;> simp [sign, h])
  obtain ⟨e, he, _⟩ := hcert (fun _ => 1) (by simp)
  have recover (m : ComplexMeasure UnitAddCircle) [IsFiniteMeasure m.variation]
      (hm : ∀ᵐ t ∂m.variation, t ∈ T) :
      cIntegral m (trigPoly fc d) + cIntegral m (trigPoly fc e) = 2 * m S := by
    unfold cIntegral
    rw [← VectorMeasure.integral_fun_add (integ m (ct d)) (integ m (ct e))]
    calc
      _ = m.integral (S.indicator (fun _ => (2 : ℂ))) B := by
        apply VectorMeasure.integral_congr_ae
        filter_upwards [hm] with t ht
        rw [hd t ht, he t ht]
        by_cases h : t ∈ S <;> simp [sign, h] <;> norm_num
      _ = _ := VectorMeasure.integral_indicator_const _ hS
  have eq := recover ν concentrated
  rw [eqint d, eqint e, recover μ μconc] at eq
  exact (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) eq).symm

end SuperResolution
