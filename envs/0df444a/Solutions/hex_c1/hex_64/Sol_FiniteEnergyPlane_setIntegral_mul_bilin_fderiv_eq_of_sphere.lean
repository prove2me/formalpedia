-- Prove2me | solution 1 for FiniteEnergyPlane.setIntegral_mul_bilin_fderiv_eq_of_sphere
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-04T15:25:57.608304+00:00
-- url     : https://prove2.me/submissions/cbcefa84-cb78-418c-bc1a-edbd3148ac49

import Mathlib
import Theorems.hex_66.hex_6a.Thm_FiniteEnergyPlane_integral_mul_bilin_fderiv_eq
import Theorems.hex_6a.hex_5b.Thm_FiniteEnergyPlane_exists_cutoff



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff

set_option maxHeartbeats 4000000 in
theorem setIntegral_mul_bilin_fderiv_eq_of_sphere_aux {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (σ : F →L[ℝ] F →L[ℝ] ℝ) (hσ : ∀ v w, σ v w = -σ w v) {U : Set ℂ}
    (hU : IsOpen U) {u : ℂ → F} (hu : ContDiffOn ℝ 2 u (U ∩ closedBall 0 1)) {ψ : ℂ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (U ∩ closedBall 0 1)) {C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ U)
    (hψC : ∀ z ∈ closedBall (0 : ℂ) 1, z ∉ C → ψ z = 0) (q : F)
    (hbd : ∀ z ∈ U ∩ sphere (0 : ℂ) 1,
      σ (u z - q) (fderivWithin ℝ u (U ∩ closedBall 0 1) z (Complex.I * z)) = 0) :
    ∫ z in ball (0 : ℂ) 1, ψ z * σ (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I) =
      -(1 / 2) * ∫ z in ball (0 : ℂ) 1, (fderiv ℝ ψ z 1 * σ (u z - q) (fderiv ℝ u z Complex.I) -
        fderiv ℝ ψ z Complex.I * σ (u z - q) (fderiv ℝ u z 1)) := by
  set S := U ∩ closedBall (0 : ℂ) 1 with hS
  set B := ball (0 : ℂ) 1 with hB
  have hV : IsOpen (U ∩ B) := hU.inter isOpen_ball
  have hVS : U ∩ B ⊆ S := inter_subset_inter_right _ ball_subset_closedBall
  have hSn : ∀ z ∈ U ∩ B, S ∈ 𝓝 z := fun z hz => mem_of_superset (hV.mem_nhds hz) hVS
  have huS : UniqueDiffOn ℝ S := by
    have h1 : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
      uniqueDiffOn_convex (convex_closedBall 0 1) (by
        rw [interior_closedBall (0 : ℂ) one_ne_zero]; exact ⟨0, mem_ball_self one_pos⟩)
    rw [hS, inter_comm]; exact h1.inter hU
  set Du := fderivWithin ℝ u S with hDu
  set Dψ := fderivWithin ℝ ψ S with hDψ
  have hDuc : ContinuousOn Du S := hu.continuousOn_fderivWithin huS (by norm_num)
  have hDψc : ContinuousOn Dψ S := hψ.continuousOn_fderivWithin huS le_rfl
  have huc : ContinuousOn u S := hu.continuousOn
  have hψc : ContinuousOn ψ S := hψ.continuousOn
  have hDueq : ∀ z ∈ U ∩ B, fderiv ℝ u z = Du z := fun z hz =>
    (fderivWithin_of_mem_nhds (hSn z hz)).symm
  have hDψeq : ∀ z ∈ U ∩ B, fderiv ℝ ψ z = Dψ z := fun z hz =>
    (fderivWithin_of_mem_nhds (hSn z hz)).symm
  -- off `C` inside the open disk, `ψ` and its derivative vanish
  have hCcl : IsClosed C := hC.isClosed
  have hψ0 : ∀ z ∈ B, z ∉ C → ψ =ᶠ[𝓝 z] 0 := by
    intro z hzB hzC
    filter_upwards [(isOpen_ball.inter hCcl.isOpen_compl).mem_nhds ⟨hzB, hzC⟩] with y hy
    exact hψC y (ball_subset_closedBall hy.1) hy.2
  have hDψ0 : ∀ z ∈ B, z ∉ C → fderiv ℝ ψ z = 0 := fun z hzB hzC => by
    rw [(hψ0 z hzB hzC).fderiv_eq]; exact fderiv_const_apply 0
  have hCS : C ∩ closedBall 0 1 ⊆ S := fun z hz => ⟨hCU hz.1, hz.2⟩
  have hCD : IsCompact (C ∩ closedBall (0 : ℂ) 1) := hC.inter_right isClosed_closedBall
  -- integrability on `B` of functions that agree with an indicator of a function continuous on `C ∩ D`
  have hInt : ∀ g : ℂ → ℝ, ContinuousOn g (C ∩ closedBall 0 1) → ∀ f : ℂ → ℝ,
      (∀ z ∈ B, f z = (C ∩ closedBall 0 1).indicator g z) → IntegrableOn f B := by
    intro g hg f hf
    have h1 : Integrable ((C ∩ closedBall 0 1).indicator g) :=
      (hg.integrableOn_compact hCD).integrable_indicator (hCD.isClosed.measurableSet)
    exact h1.integrableOn.congr_fun (fun z hz => (hf z hz).symm) measurableSet_ball
  -- the two integrands
  set fL : ℂ → ℝ := fun z => ψ z * σ (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I) with hfL
  set fR : ℂ → ℝ := fun z => fderiv ℝ ψ z 1 * σ (u z - q) (fderiv ℝ u z Complex.I) -
        fderiv ℝ ψ z Complex.I * σ (u z - q) (fderiv ℝ u z 1) with hfR
  set gL : ℂ → ℝ := fun z => ψ z * σ (Du z 1) (Du z Complex.I) with hgL
  set gR : ℂ → ℝ := fun z => Dψ z 1 * σ (u z - q) (Du z Complex.I) -
        Dψ z Complex.I * σ (u z - q) (Du z 1) with hgR
  have hgLc : ContinuousOn gL S :=
    hψc.mul ((σ.continuous.comp_continuousOn (hDuc.clm_apply continuousOn_const)).clm_apply
      (hDuc.clm_apply continuousOn_const))
  have hwc : ContinuousOn (fun z => σ (u z - q)) S :=
    σ.continuous.comp_continuousOn (huc.sub continuousOn_const)
  have hgRc : ContinuousOn gR S :=
    ((hDψc.clm_apply continuousOn_const).mul (hwc.clm_apply (hDuc.clm_apply continuousOn_const))).sub
      ((hDψc.clm_apply continuousOn_const).mul (hwc.clm_apply (hDuc.clm_apply continuousOn_const)))
  have hfLeq : ∀ z ∈ B, fL z = (C ∩ closedBall 0 1).indicator gL z := by
    intro z hz
    by_cases hzC : z ∈ C
    · rw [indicator_of_mem (show z ∈ C ∩ closedBall 0 1 from ⟨hzC, ball_subset_closedBall hz⟩)]
      simp only [hfL, hgL, hDueq z ⟨hCU hzC, hz⟩]
    · rw [indicator_of_notMem (fun h => hzC h.1)]
      simp only [hfL, hψC z (ball_subset_closedBall hz) hzC, zero_mul]
  have hfReq : ∀ z ∈ B, fR z = (C ∩ closedBall 0 1).indicator gR z := by
    intro z hz
    by_cases hzC : z ∈ C
    · rw [indicator_of_mem (show z ∈ C ∩ closedBall 0 1 from ⟨hzC, ball_subset_closedBall hz⟩)]
      simp only [hfR, hgR, hDueq z ⟨hCU hzC, hz⟩, hDψeq z ⟨hCU hzC, hz⟩]
    · rw [indicator_of_notMem (fun h => hzC h.1)]
      simp only [hfR, hDψ0 z hz hzC, ContinuousLinearMap.zero_apply, zero_mul, sub_zero]
  have hfLi : IntegrableOn fL B := hInt gL (hgLc.mono hCS) fL hfLeq
  have hfRi : IntegrableOn fR B := hInt gR (hgRc.mono hCS) fR hfReq
  -- the radial cutoff `χ ε`, equal to `1` where `1 - |z|² ≥ 2ε` and to `0` where `1 - |z|² ≤ ε`
  obtain ⟨φ, hφc, hφ1, hφ0, hφb, -, hφd0, Mφ, hMφ⟩ := exists_cutoff
  have hφdiff : Differentiable ℝ φ := hφc.differentiable one_ne_zero
  have hφdlow : ∀ t, t < 1 / 4 → deriv φ t = 0 := by
    intro t ht
    have h : φ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht] with y hy using hφ1 y (le_of_lt hy)
    rw [h.deriv_eq]; exact deriv_const t 1
  set τ : ℝ → ℂ → ℝ := fun ε z => 5 / 4 - (1 - ‖z‖ ^ 2) * (2 * ε)⁻¹ with hτ
  set χ : ℝ → ℂ → ℝ := fun ε z => φ (τ ε z) with hχ
  have hτC : ∀ ε, ContDiff ℝ 1 (τ ε) := fun ε =>
    contDiff_const.sub ((contDiff_const.sub (contDiff_norm_sq ℝ)).mul contDiff_const)
  have hχC : ∀ ε, ContDiff ℝ 1 (χ ε) := fun ε => hφc.comp (hτC ε)
  have hχb : ∀ ε z, 0 ≤ χ ε z ∧ χ ε z ≤ 1 := fun ε z => hφb _
  have hχ1 : ∀ ε, 0 < ε → ∀ z, 2 * ε ≤ 1 - ‖z‖ ^ 2 → χ ε z = 1 := by
    intro ε hε z hz
    refine hφ1 _ ?_
    have : 1 ≤ (1 - ‖z‖ ^ 2) / (2 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
    simp only [hτ, ← div_eq_mul_inv]; linarith
  have hχ0 : ∀ ε, 0 < ε → ∀ z, 1 - ‖z‖ ^ 2 ≤ ε → χ ε z = 0 := by
    intro ε hε z hz
    refine hφ0 _ ?_
    have : (1 - ‖z‖ ^ 2) / (2 * ε) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    simp only [hτ, ← div_eq_mul_inv]; linarith
  have hχd : ∀ ε, 0 < ε → ∀ z h, fderiv ℝ (χ ε) z h = deriv φ (τ ε z) * (inner ℝ z h / ε) := by
    intro ε hε z h
    have h1 : HasFDerivAt (fun y : ℂ => ‖y‖ ^ 2) (2 • innerSL ℝ z) z :=
      (hasStrictFDerivAt_norm_sq z).hasFDerivAt
    have h2 := ((h1.const_sub 1).mul_const (2 * ε)⁻¹).const_sub (5 / 4 : ℝ)
    have h3 := (hφdiff (τ ε z)).hasDerivAt.comp_hasFDerivAt z h2
    rw [show χ ε = φ ∘ τ ε from rfl, h3.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply, smul_eq_mul,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
  have hχdc : ∀ ε, Continuous (fderiv ℝ (χ ε)) := fun ε => (hχC ε).continuous_fderiv (by norm_num)
  have hχdiff : ∀ ε, Differentiable ℝ (χ ε) := fun ε => (hχC ε).differentiable one_ne_zero
  -- the boundary-layer integrand
  set G2 : ℝ → ℂ → ℝ := fun ε z => fderiv ℝ (χ ε) z 1 * σ (u z - q) (fderiv ℝ u z Complex.I) -
        fderiv ℝ (χ ε) z Complex.I * σ (u z - q) (fderiv ℝ u z 1) with hG2
  -- the identity for each small `ε`
  have hid : ∀ ε, 0 < ε → ε < 1 / 2 →
      ∫ z in B, χ ε z * fL z = -(1 / 2) * ((∫ z in B, χ ε z * fR z) + ∫ z in B, ψ z * G2 ε z) := by
    intro ε hε hε2
    set Kε := C ∩ {z : ℂ | ‖z‖ ^ 2 ≤ 1 - ε} with hKε
    have hKεc : IsCompact Kε :=
      hC.inter_right (isClosed_le (continuous_norm.pow 2) continuous_const)
    have hKεV : Kε ⊆ U ∩ B := by
      intro z hz
      refine ⟨hCU hz.1, ?_⟩
      rw [hB, mem_ball_zero_iff]
      have h1 : ‖z‖ ^ 2 < 1 := by have := hz.2; simp only [mem_setOf_eq] at this; linarith
      nlinarith [norm_nonneg z]
    set ψε : ℂ → ℝ := fun z => ψ z * χ ε z with hψε
    have hψεsupp : ∀ z, z ∉ Kε → ψε z = 0 := by
      intro z hz
      by_cases hn : ‖z‖ ^ 2 ≤ 1 - ε
      · have hzC : z ∉ C := fun h => hz ⟨h, hn⟩
        have hzD : z ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_closedBall_zero_iff]; nlinarith [norm_nonneg z]
        simp only [hψε, hψC z hzD hzC, zero_mul]
      · simp only [hψε, hχ0 ε hε z (by linarith), mul_zero]
    have hψεev : ∀ z, z ∉ Kε → ψε =ᶠ[𝓝 z] 0 := by
      intro z hz
      filter_upwards [hKεc.isClosed.isOpen_compl.mem_nhds hz] with y hy using hψεsupp y hy
    have hψεC : ContDiff ℝ 1 ψε := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ U ∩ B
      · exact (hψ.contDiffAt (hSn z hz)).mul (hχC ε).contDiffAt
      · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (hψεev z (fun h => hz (hKεV h)))
    have hψεts : tsupport ψε ⊆ Kε :=
      closure_minimal (fun z hz => by by_contra h; exact hz (hψεsupp z h)) hKεc.isClosed
    have hψεcs : HasCompactSupport ψε := hKεc.of_isClosed_subset (isClosed_tsupport _) hψεts
    have hStokes := integral_mul_bilin_fderiv_eq σ hσ hV (hu.mono hVS) hψεC hψεcs
      (hψεts.trans hKεV) q
    -- derivative of `ψε`
    have hdψε : ∀ z ∈ B, fderiv ℝ ψε z = ψ z • fderiv ℝ (χ ε) z + χ ε z • fderiv ℝ ψ z := by
      intro z hz
      by_cases hzC : z ∈ C
      · have hd : DifferentiableAt ℝ ψ z :=
          (hψ.contDiffAt (hSn z ⟨hCU hzC, hz⟩)).differentiableAt (by norm_num)
        exact fderiv_mul hd (hχdiff ε z)
      · have h1 : ψε =ᶠ[𝓝 z] 0 := by
          filter_upwards [hψ0 z hz hzC] with y hy
          simp only [hψε, hy, Pi.zero_apply, zero_mul]
        rw [h1.fderiv_eq, hDψ0 z hz hzC, (hψ0 z hz hzC).eq_of_nhds]
        simp
    have hdψε0 : ∀ z, z ∉ B → fderiv ℝ ψε z = 0 := fun z hz => by
      rw [(hψεev z (fun h => hz (hKεV h).2)).fderiv_eq]; exact fderiv_const_apply 0
    -- integrability of the two pieces
    have hI1 : IntegrableOn (fun z => χ ε z * fR z) B :=
      hInt (fun z => χ ε z * gR z) ((hχC ε).continuous.continuousOn.mul (hgRc.mono hCS)) _
        (fun z hz => by
          rw [hfReq z hz]
          by_cases hz' : z ∈ C ∩ closedBall 0 1
          · rw [indicator_of_mem hz', indicator_of_mem hz']
          · rw [indicator_of_notMem hz', indicator_of_notMem hz', mul_zero])
    have hG2c : ContinuousOn (fun z => ψ z * (fderiv ℝ (χ ε) z 1 * σ (u z - q) (Du z Complex.I) -
        fderiv ℝ (χ ε) z Complex.I * σ (u z - q) (Du z 1))) S :=
      hψc.mul ((((hχdc ε).clm_apply continuous_const).continuousOn.mul
        (hwc.clm_apply (hDuc.clm_apply continuousOn_const))).sub
        (((hχdc ε).clm_apply continuous_const).continuousOn.mul
        (hwc.clm_apply (hDuc.clm_apply continuousOn_const))))
    have hI2 : IntegrableOn (fun z => ψ z * G2 ε z) B :=
      hInt _ (hG2c.mono hCS) _ (fun z hz => by
          by_cases hzC : z ∈ C
          · rw [indicator_of_mem (show z ∈ C ∩ closedBall 0 1 from
              ⟨hzC, ball_subset_closedBall hz⟩)]
            simp only [hG2, hDueq z ⟨hCU hzC, hz⟩]
          · rw [indicator_of_notMem (fun h => hzC h.1)]
            simp only [hψC z (ball_subset_closedBall hz) hzC, zero_mul])
    have hL : ∫ z, ψε z * σ (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I) = ∫ z in B, χ ε z * fL z := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) (fun z hz => by
        simp only [hψεsupp z (fun h => hz (hKεV h).2), zero_mul])]
      refine setIntegral_congr_fun measurableSet_ball (fun z _ => ?_)
      simp only [hψε, hfL]; ring
    have hR : ∫ z, (fderiv ℝ ψε z 1 * σ (u z - q) (fderiv ℝ u z Complex.I) -
        fderiv ℝ ψε z Complex.I * σ (u z - q) (fderiv ℝ u z 1)) =
        ∫ z in B, (χ ε z * fR z + ψ z * G2 ε z) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) (fun z hz => by
        simp only [hdψε0 z hz, ContinuousLinearMap.zero_apply, zero_mul, sub_zero])]
      refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
      simp only [hdψε z hz, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        smul_eq_mul, hfR, hG2]
      ring
    rw [← hL, hStokes, hR, integral_add hI1 hI2]
  -- limits of the interior terms
  have hlim : ∀ f : ℂ → ℝ, IntegrableOn f B →
      Tendsto (fun ε => ∫ z in B, χ ε z * f z) (𝓝[>] 0) (𝓝 (∫ z in B, f z)) := by
    intro f hf
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖)
      (Eventually.of_forall fun ε => ((hχC ε).continuous.aestronglyMeasurable).mul
        hf.aestronglyMeasurable)
      (Eventually.of_forall fun ε => Eventually.of_forall fun z => ?_) hf.norm ?_
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hχb ε z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχb ε z).2
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hz1 : 0 < 1 - ‖z‖ ^ 2 := by
        rw [hB, mem_ball_zero_iff] at hz; nlinarith [norm_nonneg z]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (1 - ‖z‖ ^ 2) / 2 by positivity)] with ε hε
      rw [hχ1 ε hε.1 z (by linarith [hε.2]), one_mul]
  -- the boundary layer: `ψ G2 ε = (φ'(τ)/ε) T` on `B`
  set T : ℂ → ℝ := fun z => ψ z * σ (u z - q) (fderiv ℝ u z (Complex.I * z)) with hT
  have hIz : ∀ z : ℂ, Complex.I * z = z.re • Complex.I + (-z.im) • (1 : ℂ) := by
    intro z; apply Complex.ext <;> simp
  have hG2T : ∀ ε, 0 < ε → ∀ z, ψ z * G2 ε z = deriv φ (τ ε z) / ε * T z := by
    intro ε hε z
    simp only [hG2, hT, hχd ε hε, hIz z, map_add, map_smul, smul_eq_mul, map_neg,
      Complex.inner, Complex.conj_re, Complex.conj_im, one_mul, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.one_re]
    field_simp
    ring
  -- `T` is small near the unit circle
  have hTsmall : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ B, 1 - 2 * ε ≤ ‖z‖ ^ 2 → |T z| < δ := by
    intro δ hδ
    obtain ⟨δ₀, hδ₀, hδ₀U⟩ := hC.exists_cthickening_subset_open hU hCU
    set K₂ := cthickening δ₀ C ∩ closedBall (0 : ℂ) 1 with hK₂
    have hK₂c : IsCompact K₂ := (hC.cthickening).inter_right isClosed_closedBall
    have hK₂S : K₂ ⊆ S := fun z hz => ⟨hδ₀U hz.1, hz.2⟩
    set T' : ℂ → ℝ := fun z => ψ z * σ (u z - q) (Du z (Complex.I * z)) with hT'
    have hT'c : ContinuousOn T' S :=
      hψc.mul (hwc.clm_apply (hDuc.clm_apply (continuous_const.mul continuous_id).continuousOn))
    obtain ⟨κ, hκ, hκT⟩ := Metric.uniformContinuousOn_iff.1
      (hK₂c.uniformContinuousOn_of_continuous (hT'c.mono hK₂S)) δ hδ
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (min (κ / 2) (δ₀ / 2)) (1 / 4) by
      positivity)] with ε hε z hzB hz2
    have hε0 := hε.1
    have hεκ : ε < κ / 2 := hε.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hεδ : ε < δ₀ / 2 := hε.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hε4 : ε < 1 / 4 := hε.2.trans_le (min_le_right _ _)
    by_cases hzC : z ∈ C
    · have hzV : z ∈ U ∩ B := ⟨hCU hzC, hzB⟩
      have hz1 : ‖z‖ < 1 := by rw [hB, mem_ball_zero_iff] at hzB; exact hzB
      have hzpos : 0 < ‖z‖ := by
        by_contra h
        have : ‖z‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg z)
        rw [this] at hz2; linarith
      set y : ℂ := z / (‖z‖ : ℂ) with hy
      have hyn : ‖y‖ = 1 := by
        rw [hy, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzpos,
          div_self hzpos.ne']
      have hdist : dist z y = 1 - ‖z‖ := by
        rw [dist_eq_norm, hy]
        have hz0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hzpos.ne'
        have : z - z / (‖z‖ : ℂ) = ((‖z‖ - 1) / ‖z‖ : ℝ) • z := by
          rw [Complex.real_smul]; push_cast; field_simp
        rw [this, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hzpos,
          abs_of_nonpos (by linarith)]
        field_simp; ring
      have hd2 : 1 - ‖z‖ ≤ 2 * ε := by nlinarith [norm_nonneg z]
      have hyC : y ∈ cthickening δ₀ C :=
        mem_cthickening_of_dist_le y z δ₀ C hzC (by rw [dist_comm, hdist]; linarith)
      have hyK : y ∈ K₂ := ⟨hyC, by rw [mem_closedBall_zero_iff, hyn]⟩
      have hzK : z ∈ K₂ := ⟨self_subset_cthickening C hzC, ball_subset_closedBall hzB⟩
      have hTy : T' y = 0 := by
        simp only [hT', hbd y ⟨hδ₀U hyC, by rw [mem_sphere_zero_iff_norm, hyn]⟩, mul_zero]
      have h := hκT z hzK y hyK (by rw [hdist]; linarith)
      rw [hTy, Real.dist_eq, sub_zero] at h
      have hTz : T z = T' z := by simp only [hT, hT', hDueq z hzV]
      rw [hTz]; exact h
    · have : T z = 0 := by
        simp only [hT, hψC z (ball_subset_closedBall hzB) hzC, zero_mul]
      rw [this, abs_zero]; exact hδ
  -- volume of the boundary layer
  have hMφ0 : 0 ≤ Mφ := (abs_nonneg _).trans (hMφ 0)
  have hvolB : ∀ r : ℝ, 0 ≤ r → volume.real (ball (0 : ℂ) r) = r ^ 2 * Real.pi := by
    intro r hr
    simp [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, hr]
  have hlayer : ∀ ε, 0 < ε → ε < 1 / 2 →
      volume.real (B ∩ {z : ℂ | 1 - 2 * ε ≤ ‖z‖ ^ 2}) ≤ 2 * Real.pi * ε := by
    intro ε hε hε2
    set ρ := Real.sqrt (1 - 2 * ε) with hρ
    have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
    have hρ2 : ρ ^ 2 = 1 - 2 * ε := Real.sq_sqrt (by linarith)
    have hρ1 : ρ ≤ 1 := by nlinarith
    have hsub : B ∩ {z : ℂ | 1 - 2 * ε ≤ ‖z‖ ^ 2} ⊆ ball (0 : ℂ) 1 \ ball 0 ρ := by
      rintro z ⟨hzB, hz⟩
      refine ⟨hzB, fun h => ?_⟩
      rw [mem_ball_zero_iff] at h
      simp only [mem_setOf_eq] at hz
      nlinarith [norm_nonneg z]
    calc volume.real (B ∩ {z : ℂ | 1 - 2 * ε ≤ ‖z‖ ^ 2})
        ≤ volume.real (ball (0 : ℂ) 1 \ ball 0 ρ) := measureReal_mono hsub (measure_ne_top_of_subset diff_subset measure_ball_lt_top.ne)
      _ = volume.real (ball (0 : ℂ) 1) - volume.real (ball (0 : ℂ) ρ) :=
          measureReal_sdiff (ball_subset_ball hρ1) measurableSet_ball
      _ = 2 * Real.pi * ε := by rw [hvolB 1 zero_le_one, hvolB ρ hρ0, hρ2]; ring
  -- the boundary term tends to zero
  haveI hBfin : IsFiniteMeasure (volume.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hlim2 : Tendsto (fun ε => ∫ z in B, ψ z * G2 ε z) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    set δ := η / (2 * Real.pi * (Mφ + 1)) with hδ
    have hδ0 : 0 < δ := by positivity
    filter_upwards [hTsmall δ hδ0, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hεT hε
    obtain ⟨hε0, hε2⟩ := hε
    set A := {z : ℂ | 1 - 2 * ε ≤ ‖z‖ ^ 2} with hA
    have hAm : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
    have hbound : ∀ᵐ z ∂(volume.restrict B), ‖ψ z * G2 ε z‖ ≤ A.indicator (fun _ => Mφ / ε * δ) z := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [hG2T ε hε0 z]
      by_cases hd : deriv φ (τ ε z) = 0
      · rw [hd, zero_div, zero_mul, norm_zero]
        exact indicator_nonneg (fun _ _ => by positivity) _
      · have hτ4 : 1 / 4 ≤ τ ε z := by
          by_contra h; exact hd (hφdlow _ (lt_of_not_ge h))
        have hzA : z ∈ A := by
          simp only [hA, mem_setOf_eq]
          simp only [hτ] at hτ4
          have : (1 - ‖z‖ ^ 2) * (2 * ε)⁻¹ ≤ 1 := by linarith
          rw [← div_eq_mul_inv, div_le_one (by positivity)] at this
          linarith
        rw [indicator_of_mem hzA, norm_mul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_pos hε0]
        exact mul_le_mul (div_le_div_of_nonneg_right (hMφ _) hε0.le) (hεT z hz hzA).le
          (abs_nonneg _) (by positivity)
    have hgi : Integrable (A.indicator (fun _ => Mφ / ε * δ)) (volume.restrict B) :=
      (integrable_const _).indicator hAm |>.mono_measure le_rfl
    have h1 := norm_integral_le_of_norm_le hgi hbound
    rw [integral_indicator_const _ hAm, measureReal_restrict_apply hAm, inter_comm,
      smul_eq_mul] at h1
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    calc ‖∫ z in B, ψ z * G2 ε z‖ ≤ volume.real (B ∩ A) * (Mφ / ε * δ) := h1
      _ ≤ 2 * Real.pi * ε * (Mφ / ε * δ) :=
          mul_le_mul_of_nonneg_right (hlayer ε hε0 hε2) (by positivity)
      _ = 2 * Real.pi * Mφ * δ := by field_simp
      _ < η := by
          rw [hδ]
          have hπ : 0 < 2 * Real.pi * (Mφ + 1) := by positivity
          rw [show 2 * Real.pi * Mφ * (η / (2 * Real.pi * (Mφ + 1))) =
            η * (Mφ / (Mφ + 1)) by field_simp]
          have : Mφ / (Mφ + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
          nlinarith
  -- conclusion
  have hlimR := (hlim fR hfRi).add hlim2
  rw [add_zero] at hlimR
  have hlimR' := hlimR.const_mul (-(1 / 2))
  have heq : (fun ε => ∫ z in B, χ ε z * fL z) =ᶠ[𝓝[>] 0]
      fun ε => -(1 / 2) * ((∫ z in B, χ ε z * fR z) + ∫ z in B, ψ z * G2 ε z) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with ε hε
    exact hid ε hε.1 hε.2
  exact tendsto_nhds_unique ((hlim fL hfLi).congr' heq) hlimR'

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff

theorem solution {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (σ : F →L[ℝ] F →L[ℝ] ℝ) (hσ : ∀ v w, σ v w = -σ w v) {U : Set ℂ}
    (hU : IsOpen U) {u : ℂ → F} (hu : ContDiffOn ℝ 2 u (U ∩ closedBall 0 1)) {ψ : ℂ → ℝ}
    (hψ : ContDiffOn ℝ 1 ψ (U ∩ closedBall 0 1)) {C : Set ℂ} (hC : IsCompact C) (hCU : C ⊆ U)
    (hψC : ∀ z ∈ closedBall (0 : ℂ) 1, z ∉ C → ψ z = 0) (q : F)
    (hbd : ∀ z ∈ U ∩ sphere (0 : ℂ) 1,
      σ (u z - q) (fderivWithin ℝ u (U ∩ closedBall 0 1) z (Complex.I * z)) = 0) :
    ∫ z in ball (0 : ℂ) 1, ψ z * σ (fderiv ℝ u z 1) (fderiv ℝ u z Complex.I) =
      -(1 / 2) * ∫ z in ball (0 : ℂ) 1, (fderiv ℝ ψ z 1 * σ (u z - q) (fderiv ℝ u z Complex.I) -
        fderiv ℝ ψ z Complex.I * σ (u z - q) (fderiv ℝ u z 1)) :=
  setIntegral_mul_bilin_fderiv_eq_of_sphere_aux σ hσ hU hu hψ hC hCU hψC q hbd
