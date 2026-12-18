-- Prove2me | solution 1 for SelectionBiasReg.theorem_5_4
-- status  : ACCEPTED   (prove)
-- author  : @amenyxia
-- created : 2026-12-18T07:10:35.997608+00:00
-- url     : https://prove2.me/submissions/be40a546-57c1-42d0-b8de-24bbe650c0a2

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_a5.hex_49.Def_SelectionBiasReg_Identification
import Definitions.hex_1e.hex_46.Def_SelectionBiasReg_AhnPowell

open MeasureTheory ProbabilityTheory SelectionBiasReg

theorem solution {d : ℕ} (z : Rd d → Rd d) (hz : Measurable z) :
    Condition1 (thetaAPGamma d z) := by
  intro θ hθ θ' hθ' hD hpos hker
  rcases hθ with ⟨⟨hθ_wf, hθ_lin, hθ_int, lam, hlam_meas, hlam_ae⟩, hθ_ap, hθ_det⟩
  rcases hθ' with ⟨⟨hθ'_wf, hθ'_lin, hθ'_int, lam', hlam'_meas, hlam'_ae⟩, hθ'_ap, hθ'_det⟩
  rcases hθ_lin with ⟨w, hw⟩
  rcases hθ'_lin with ⟨w', hw'⟩
  have hD' : θ'.D = θ.D := hD.symm
  have : IsProbabilityMeasure θ.D := hθ_wf.2.2.1
  have : IsProbabilityMeasure θ'.D := hθ'_wf.2.2.1
  -- Extract a.e. equality of observed kernels for each x
  have hker_ae : ∀ᵐ x ∂θ.D, ∀ᵐ y ∂volume,
      obsKernel θ.f θ.s θ.q x y = obsKernel θ'.f θ'.s θ'.q x y := by
    exact Measure.ae_ae_of_ae_prod hker
  have hp_ae : propensity θ =ᵐ[θ.D] propensity θ' := by
    filter_upwards [hker_ae] with x hx
    exact integral_congr_ae hx
  have hm_ae : selectedMean θ =ᵐ[θ.D] selectedMean θ' := by
    filter_upwards [hker_ae, hp_ae] with x hx hpx
    simp only [selectedMean, hpx]
    congr 1
    exact integral_congr_ae (hx.mono fun y hy => by simp [hy])
  -- Measurability of propensity θ
  have hker_meas : Measurable (fun p : Rd d × ℝ => obsKernel θ.f θ.s θ.q p.1 p.2) := by
    have hf : Measurable θ.f := hθ_wf.1
    have hs : Measurable (Function.uncurry θ.s) := hθ_wf.2.1.1
    have hq : Measurable θ.q := hθ_wf.2.2.2.1
    exact (hs.comp (measurable_fst.prodMk measurable_snd)).mul
      (hq.comp (measurable_snd.sub (hf.comp measurable_fst)))
  have hp_meas : Measurable (propensity θ) := by
    change Measurable (fun x => ∫ y, obsKernel θ.f θ.s θ.q x y ∂volume)
    exact hker_meas.stronglyMeasurable.integral_prod_right'.measurable
  -- Propensity is in [0, 1]
  have hp_nonneg : ∀ x, 0 ≤ propensity θ x := by
    intro x
    apply integral_nonneg
    intro y
    exact mul_nonneg (hθ_wf.2.1.2 x y).1 (hθ_wf.2.2.2.2.1 (y - θ.f x))
  have hp_le_one : ∀ x, propensity θ x ≤ 1 := by
    intro x
    have hq_int : Integrable (fun y => θ.q (y - θ.f x)) volume := by
      have hq_nn : ∀ t, 0 ≤ θ.q t := hθ_wf.2.2.2.2.1
      have hq_lint : ∫⁻ t, ENNReal.ofReal (θ.q t) ∂volume = 1 := hθ_wf.2.2.2.2.2
      have hshift : ∫⁻ y, ENNReal.ofReal (θ.q (y - θ.f x)) ∂volume = 1 := by
        simpa using (lintegral_sub_right_eq_self (fun t => ENNReal.ofReal (θ.q t)) (θ.f x)).trans hq_lint
      refine ⟨(hθ_wf.2.2.2.1.comp (measurable_id.sub_const _)).aestronglyMeasurable, ?_⟩
      simp only [HasFiniteIntegral]
      have : (fun y => ‖θ.q (y - θ.f x)‖ₑ) = fun y => ENNReal.ofReal (θ.q (y - θ.f x)) := by
        ext y; simp [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hq_nn _)]
      rw [this, hshift]
      exact ENNReal.one_lt_top
    have h_le : ∀ y, obsKernel θ.f θ.s θ.q x y ≤ θ.q (y - θ.f x) := by
      intro y
      exact mul_le_of_le_one_left (hθ_wf.2.2.2.2.1 _) (hθ_wf.2.1.2 x y).2
    have h_int_ker : Integrable (fun y => obsKernel θ.f θ.s θ.q x y) volume := by
      refine hq_int.mono ((hker_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) ?_
      filter_upwards with y
      dsimp only [obsKernel]
      rw [Real.norm_of_nonneg (mul_nonneg (hθ_wf.2.1.2 x y).1 (hθ_wf.2.2.2.2.1 _)),
          Real.norm_of_nonneg (hθ_wf.2.2.2.2.1 _)]
      exact h_le y
    calc propensity θ x
        = ∫ y, obsKernel θ.f θ.s θ.q x y ∂volume := rfl
      _ ≤ ∫ y, θ.q (y - θ.f x) ∂volume := integral_mono h_int_ker hq_int h_le
      _ = 1 := by
          rw [integral_sub_right_eq_self θ.q (θ.f x)]
          have hq_nn := hθ_wf.2.2.2.2.1
          have hq_lint := hθ_wf.2.2.2.2.2
          rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hq_nn)
            hθ_wf.2.2.2.1.aestronglyMeasurable]
          rw [hq_lint]
          simp
  -- selectedLaw θ is a finite measure
  have : IsFiniteMeasure (selectedLaw θ) := by
    constructor
    change (θ.D.withDensity (fun x => ENNReal.ofReal (propensity θ x))) Set.univ < ⊤
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    calc ∫⁻ x, ENNReal.ofReal (propensity θ x) ∂θ.D
        ≤ ∫⁻ _, (1 : ENNReal) ∂θ.D := lintegral_mono fun x => ENNReal.ofReal_le_one.mpr (hp_le_one x)
      _ = θ.D Set.univ := by simp
      _ = 1 := measure_univ
      _ < ⊤ := ENNReal.one_lt_top
  -- Let u = w - w'
  let u : Rd d := w - w'
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hww' : w = w' := sub_eq_zero.mp hu0
    have hfeq : ∀ x, θ.f x = θ'.f x := fun x => by rw [hw x, hw' x, hww']
    have hempty : {x | θ.f x ≠ θ'.f x} = ∅ := by ext x; simp [hfeq x]
    rw [hempty, measure_empty] at hpos
    exact lt_irrefl 0 hpos
  -- Show inner ℝ u (x - apCondMeanX θ x) = 0 for selectedLaw θ-a.e. x
  have hlam'_ae_D : ∀ᵐ x ∂θ.D, 0 < propensity θ' x →
      selectedMean θ' x = θ'.f x + lam' (propensity θ' x) := by
    simpa [hD'] using hlam'_ae
  have hdiff_ae_D : ∀ᵐ x ∂θ.D, 0 < propensity θ x →
      inner ℝ u x = lam' (propensity θ x) - lam (propensity θ x) := by
    filter_upwards [hp_ae, hm_ae, hlam_ae, hlam'_ae_D] with x hpx hmx hl1 hl2 hp_pos
    have hp'_pos : 0 < propensity θ' x := hpx ▸ hp_pos
    have h1 := hl1 hp_pos
    have h2 := hl2 hp'_pos
    rw [← hpx, ← hmx] at h2
    have hlin : inner ℝ u x = θ.f x - θ'.f x := by
      simp only [u, inner_sub_left, hw x, hw' x]
    linarith
  have hdiff_ae_sel : (fun x => inner ℝ u x) =ᵐ[selectedLaw θ]
      (fun x => lam' (propensity θ x) - lam (propensity θ x)) := by
    rw [Filter.EventuallyEq, selectedLaw, ae_withDensity_iff (hp_meas.ennreal_ofReal)]
    filter_upwards [hdiff_ae_D] with x hx hne
    have hpos_x : 0 < propensity θ x := by
      by_contra hle
      push Not at hle
      exact hne (ENNReal.ofReal_of_nonpos hle)
    exact hx hpos_x
  -- Apply condExp commutation with innerSL ℝ u
  have hm_le : MeasurableSpace.comap (propensity θ) inferInstance ≤
      (inferInstance : MeasurableSpace (Rd d)) := hp_meas.comap_le
  let L : Rd d →L[ℝ] ℝ := innerSL ℝ u
  have hL_comm : (fun x => L (apCondMeanX θ x)) =ᵐ[selectedLaw θ]
      (selectedLaw θ)[⇑L | MeasurableSpace.comap (propensity θ) inferInstance] := by
    simpa [apCondMeanX, Function.comp_def] using L.comp_condExp_comm
      (m := MeasurableSpace.comap (propensity θ) inferInstance) hθ_ap.1
  have hg_meas : Measurable[MeasurableSpace.comap (propensity θ) inferInstance]
      (fun x => lam' (propensity θ x) - lam (propensity θ x)) :=
    (hlam'_meas.sub hlam_meas).comp (Measurable.of_comap_le le_rfl)
  have hL_eq : (⇑L : Rd d → ℝ) =ᵐ[selectedLaw θ]
      (fun x => lam' (propensity θ x) - lam (propensity θ x)) := by
    simpa [L] using hdiff_ae_sel
  have hL_int : Integrable (⇑L : Rd d → ℝ) (selectedLaw θ) :=
    L.integrable_comp hθ_ap.1
  have hg_int : Integrable (fun x => lam' (propensity θ x) - lam (propensity θ x)) (selectedLaw θ) :=
    hL_int.congr hL_eq
  have hcond_g : (selectedLaw θ)[fun x => lam' (propensity θ x) - lam (propensity θ x) |
      MeasurableSpace.comap (propensity θ) inferInstance] =ᵐ[selectedLaw θ]
      (fun x => lam' (propensity θ x) - lam (propensity θ x)) :=
    (condExp_of_stronglyMeasurable hm_le hg_meas.stronglyMeasurable hg_int).eventuallyEq
  have hcond_L : (selectedLaw θ)[⇑L |
      MeasurableSpace.comap (propensity θ) inferInstance] =ᵐ[selectedLaw θ] (⇑L : Rd d → ℝ) := by
    calc (selectedLaw θ)[⇑L | MeasurableSpace.comap (propensity θ) inferInstance]
        =ᵐ[selectedLaw θ] (selectedLaw θ)[fun x => lam' (propensity θ x) - lam (propensity θ x) |
            MeasurableSpace.comap (propensity θ) inferInstance] :=
          condExp_congr_ae hL_eq
      _ =ᵐ[selectedLaw θ] (fun x => lam' (propensity θ x) - lam (propensity θ x)) := hcond_g
      _ =ᵐ[selectedLaw θ] (⇑L : Rd d → ℝ) := hL_eq.symm
  have hL_zero_sel : ∀ᵐ x ∂selectedLaw θ, inner ℝ u (x - apCondMeanX θ x) = 0 := by
    filter_upwards [hL_comm, hcond_L] with x h1 h2
    have : L (apCondMeanX θ x) = L x := h1.trans h2
    change inner ℝ u (apCondMeanX θ x) = inner ℝ u x at this
    rw [inner_sub_right, this, sub_self]
  have hL_zero_D : ∀ᵐ x ∂θ.D, 0 < propensity θ x → inner ℝ u (x - apCondMeanX θ x) = 0 := by
    rw [selectedLaw, ae_withDensity_iff hp_meas.ennreal_ofReal] at hL_zero_sel
    filter_upwards [hL_zero_sel] with x hx hp_pos
    exact hx (ENNReal.ofReal_pos.mpr hp_pos).ne'
  -- Now show (apGamma θ z).mulVec u = 0
  have hmul : (apGamma θ z).mulVec (fun j => u j) = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, apGamma, Matrix.of_apply, Pi.zero_apply]
    have hsum_eq : (∑ j : Fin d, (∫ x, apGammaIntegrand θ z i j x ∂θ.D) * u j) =
        ∫ x, ∑ j : Fin d, apGammaIntegrand θ z i j x * u j ∂θ.D := by
      simp_rw [← integral_mul_const]
      rw [← integral_finsetSum]
      intro j _
      exact (hθ_ap.2.2 i j).mul_const (u j)
    rw [hsum_eq]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hL_zero_D] with x hx
    have h_inner : (∑ j : Fin d, (x j - apCondMeanX θ x j) * u j) =
        inner ℝ u (x - apCondMeanX θ x) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    have hfactor : (∑ j : Fin d, apGammaIntegrand θ z i j x * u j) =
        propensity θ x ^ 2 * (z x i - apCondMeanZ θ z x i) *
          (∑ j : Fin d, (x j - apCondMeanX θ x j) * u j) := by
      simp only [apGammaIntegrand, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hfactor, h_inner]
    rcases lt_trichotomy (propensity θ x) 0 with hlt | heq | hgt
    · exact absurd hlt (not_lt_of_ge (hp_nonneg x))
    · simp [heq]
    · simp [hx hgt]
  have hu_fun : (fun j => u j) = 0 := Matrix.eq_zero_of_mulVec_eq_zero hθ_det hmul
  apply hu_ne
  ext j
  exact congr_fun hu_fun j
