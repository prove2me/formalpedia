-- Prove2me | solution 1 for DeGiorgi.exists_smooth_W1p_approx_of_supportedWitness
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:45:09.12908+00:00
-- url     : https://prove2.me/submissions/2bb1de40-9cfe-4cf1-8116-21fc58e8d461

import Definitions.hex_e0.hex_bd.Def_DeGiorgi_SobolevSpace_Witnesses
import Definitions.hex_be.hex_8a.Def_DeGiorgi_SobolevSpace_Approximation
import Theorems.hex_5b.hex_16.Thm_DeGiorgi_exists_smooth_compactSupport_W1p_approx_univ
section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d] in
private lemma exists_smooth_cutoff
    {K Ω : Set E}
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ η : E → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) η ∧
      HasCompactSupport η ∧
      Set.range η ⊆ Set.Icc (0 : ℝ) 1 ∧
      (∀ x ∈ K, η x = 1) ∧
      tsupport η ⊆ Ω := by
  obtain ⟨δ, hδ_pos, hδΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  rcases exists_contMDiff_support_eq_eq_one_iff
      (I := modelWithCornersSelf ℝ E) (s := Metric.thickening δ K) (t := K)
      isOpen_thickening hK.isClosed (self_subset_thickening hδ_pos K) with
    ⟨η, hη_smooth, hη_range, hη_support, hη_one_iff⟩
  refine ⟨η, contMDiff_iff_contDiff.mp hη_smooth, ?_, hη_range, ?_, ?_⟩
  · apply HasCompactSupport.intro' (K := Metric.cthickening δ K)
    · exact hK.cthickening (r := δ)
    · simpa using (isClosed_cthickening : IsClosed (Metric.cthickening δ K))
    · intro x hx
      have hxt : x ∉ tsupport η := by
        intro hxt
        have hx_closure : x ∈ closure (Metric.thickening δ K) := by
          rw [tsupport, hη_support] at hxt
          exact hxt
        exact hx ((Metric.closure_thickening_subset_cthickening δ K) hx_closure)
      exact image_eq_zero_of_notMem_tsupport hxt
  · intro x hx
    exact (hη_one_iff x).1 hx
  · rw [tsupport, hη_support]
    exact Metric.closure_thickening_subset_cthickening δ K |>.trans hδΩ
omit [NeZero d] in
private lemma tendsto_shrinkingBump_rOut :
    Tendsto (fun n => (shrinkingBump (d := d) n).rOut) atTop (nhds 0) := by
  have h :
      Tendsto (fun n : ℕ => (((n : ℝ) + 1) : ℝ)⁻¹) atTop (nhds (0 : ℝ)) :=
    by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa [shrinkingBump] using h
omit [NeZero d] in
private lemma fderiv_apply_eq_zero_of_eq_one_on_cthickening
    {K : Set E} {δ : ℝ} (hδ : 0 < δ)
    {η : E → ℝ}
    (hη_one : ∀ x ∈ Metric.cthickening δ K, η x = 1)
    {x : E} (hx : x ∈ K) (i : Fin d) :
    (fderiv ℝ η x) (EuclideanSpace.single i 1) = 0 := by
  have hη_eq : η =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x (by linarith : 0 < δ / 2)) ?_
    intro y hy
    rw [Metric.mem_ball] at hy
    have hy_closed : y ∈ Metric.closedBall x (δ / 2) := by
      rw [Metric.mem_closedBall]
      exact le_of_lt hy
    have hy_cthick_half : y ∈ Metric.cthickening (δ / 2) K :=
      Metric.closedBall_subset_cthickening hx (δ / 2) hy_closed
    have hy_cthick : y ∈ Metric.cthickening δ K :=
      Metric.cthickening_mono (by linarith : δ / 2 ≤ δ) K hy_cthick_half
    exact hη_one y hy_cthick
  rw [Filter.EventuallyEq.fderiv_eq hη_eq]
  simp
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal Convolution Pointwise
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
set_option maxHeartbeats 1000000
namespace DeGiorgi
theorem _root_.solution
    {Ω K : Set E} (hΩ : IsOpen Ω)
    {p : ℝ} (hp : 1 < p)
    {u : E → ℝ}
    (hw : MemW1pWitness (ENNReal.ofReal p) u Ω)
    (hK_compact : IsCompact K) (hKΩ : K ⊆ Ω)
    (hu_sub : tsupport u ⊆ K)
    (hgrad_sub : ∀ i : Fin d, tsupport (fun x => hw.weakGrad x i) ⊆ K) :
    ∃ φ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n)) ∧
      (∀ n, HasCompactSupport (φ n)) ∧
      (∀ n, tsupport (φ n) ⊆ Ω) ∧
      Tendsto
        (fun n => eLpNorm (fun x => φ n x - u x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) (volume.restrict Ω))
          atTop (nhds 0)) := by
  have hp_le : 1 ≤ p := le_of_lt hp
  have hK_compact_u : HasCompactSupport u := by
    apply HasCompactSupport.intro' (K := K) hK_compact hK_compact.isClosed
    intro x hx
    exact zero_outside_of_tsupport_subset (Ω := K) hu_sub hx
  obtain ⟨δ, hδ_pos, hδΩ⟩ := hK_compact.exists_cthickening_subset_open hΩ hKΩ
  let K' : Set E := Metric.cthickening δ K
  have hK'_compact : IsCompact K' := hK_compact.cthickening (r := δ)
  have hK'_Ω : K' ⊆ Ω := hδΩ
  obtain ⟨χ, hχ_smooth, hχ_compact, _hχ_range, hχ_one, hχ_sub⟩ :=
    exists_smooth_cutoff (d := d) hK'_compact hΩ hK'_Ω
  have hu_memLp_univ : MemLp u (ENNReal.ofReal p) volume := by
    have hu_eq_ind : Ω.indicator u = u := by
      ext x
      by_cases hx : x ∈ Ω
      · simp [hx]
      · simp [hx, zero_outside_of_tsupport_subset (Ω := Ω) (hu_sub.trans hKΩ) hx]
    rw [← hu_eq_ind]
    exact (MeasureTheory.memLp_indicator_iff_restrict
      (μ := volume) (s := Ω) (f := u) (p := ENNReal.ofReal p) hΩ.measurableSet).2 hw.memLp
  have hgrad_memLp_univ :
      ∀ i : Fin d, MemLp (fun x => hw.weakGrad x i) (ENNReal.ofReal p) volume := by
    intro i
    have hgi_eq_ind : Ω.indicator (fun x => hw.weakGrad x i) = fun x => hw.weakGrad x i := by
      ext x
      by_cases hx : x ∈ Ω
      · simp [hx]
      · simp [hx, zero_outside_of_tsupport_subset (Ω := Ω) (hgrad_sub i |>.trans hKΩ) hx]
    rw [← hgi_eq_ind]
    exact (MeasureTheory.memLp_indicator_iff_restrict
      (μ := volume) (s := Ω) (f := fun x => hw.weakGrad x i) (p := ENNReal.ofReal p)
      hΩ.measurableSet).2 (hw.weakGrad_component_memLp i)
  let hwUniv : MemW1pWitness (ENNReal.ofReal p) u Set.univ := by
    refine
      { memLp := by simpa [Measure.restrict_univ] using hu_memLp_univ
        weakGrad := hw.weakGrad
        weakGrad_component_memLp := by
          intro i
          simpa [Measure.restrict_univ] using hgrad_memLp_univ i
        isWeakGrad := ?_ }
    ·
      intro i φ hφ_smooth hφ_compact _hφ_sub
      let ψ : E → ℝ := fun x => χ x * φ x
      have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ := hχ_smooth.mul hφ_smooth
      have hψ_compact : HasCompactSupport ψ := by
        exact hχ_compact.mul_right (f' := φ)
      have hψ_sub : tsupport ψ ⊆ Ω := (tsupport_smul_subset_left χ φ).trans hχ_sub
      have key := hw.isWeakGrad i ψ hψ_smooth hψ_compact hψ_sub
      let ei : E := EuclideanSpace.single i 1
      have hχ_deriv_zero :
          ∀ x ∈ K, (fderiv ℝ χ x) ei = 0 := by
        intro x hx
        exact fderiv_apply_eq_zero_of_eq_one_on_cthickening
          (d := d) hδ_pos hχ_one hx i
      have hleft_pt :
          ∀ x,
            u x * (fderiv ℝ ψ x) ei =
              u x * (fderiv ℝ φ x) ei := by
        intro x
        by_cases hx : x ∈ K
        · have hχx : χ x = 1 := hχ_one x (Metric.self_subset_cthickening K hx)
          have hdχx : (fderiv ℝ χ x) ei = 0 := hχ_deriv_zero x hx
          have hχ_diff : Differentiable ℝ χ := hχ_smooth.differentiable (by simp)
          have hφ_diff : Differentiable ℝ φ := hφ_smooth.differentiable (by simp)
          rw [fderiv_fun_mul hχ_diff.differentiableAt hφ_diff.differentiableAt]
          simp [ei, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
            smul_eq_mul, hχx, hdχx]
        · have hux : u x = 0 := zero_outside_of_tsupport_subset (Ω := K) hu_sub hx
          simp [hux]
      have hright_pt :
          ∀ x,
            hw.weakGrad x i * ψ x =
              hw.weakGrad x i * φ x := by
        intro x
        by_cases hx : x ∈ K
        · have hχx : χ x = 1 := hχ_one x (Metric.self_subset_cthickening K hx)
          simp [ψ, hχx]
        · have hgx : hw.weakGrad x i = 0 :=
            zero_outside_of_tsupport_subset (Ω := K) (hgrad_sub i) hx
          simp [ψ, hgx]
      have hψ_deriv_sub : tsupport (fun x => (fderiv ℝ ψ x) ei) ⊆ Ω :=
        (tsupport_fderiv_apply_subset ℝ ei).trans hψ_sub
      have hleft_zero : ∀ x, x ∉ Ω → u x * (fderiv ℝ ψ x) ei = 0 := by
        intro x hx
        have hderivx : (fderiv ℝ ψ x) ei = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun y => (fderiv ℝ ψ y) ei) (fun h => hx (hψ_deriv_sub h))
        simp [hderivx]
      have hright_zero : ∀ x, x ∉ Ω → hw.weakGrad x i * ψ x = 0 := by
        intro x hx
        have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hψ_sub h))
        simp [hψx]
      have key_global :
          ∫ x, u x * (fderiv ℝ ψ x) ei ∂volume =
            -∫ x, hw.weakGrad x i * ψ x ∂volume := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hleft_zero,
          ← setIntegral_eq_integral_of_forall_compl_eq_zero hright_zero]
        simpa [Measure.restrict_univ] using key
      have hleft_global :
          ∫ x, u x * (fderiv ℝ ψ x) ei ∂volume =
            ∫ x, u x * (fderiv ℝ φ x) ei ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards with x
        exact hleft_pt x
      have hright_global :
          ∫ x, hw.weakGrad x i * ψ x ∂volume =
            ∫ x, hw.weakGrad x i * φ x ∂volume := by
        refine integral_congr_ae ?_
        filter_upwards with x
        exact hright_pt x
      rw [hleft_global, hright_global] at key_global
      simpa [Measure.restrict_univ] using key_global
  rcases exists_smooth_compactSupport_W1p_approx_univ (d := d) hp hwUniv hK_compact_u with
    ⟨φ, hφ_smooth, hφ_compact, hφ_sup, hφ_fun, hφ_grad⟩
  have hsmall_lt :
      ∀ᶠ n in atTop, (shrinkingBump (d := d) n).rOut < δ := by
    exact (tendsto_order.1 (tendsto_shrinkingBump_rOut (d := d))).2 _ hδ_pos
  have hsmall :
      ∀ᶠ n in atTop, (shrinkingBump (d := d) n).rOut ≤ δ := by
    exact hsmall_lt.mono fun _ hn => hn.le
  rcases Filter.eventually_atTop.1 hsmall with ⟨N, hN⟩
  let ψ : ℕ → E → ℝ := fun n => φ (n + N)
  refine ⟨ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact hφ_smooth (n + N)
  · intro n
    exact hφ_compact (n + N)
  · intro n
    have hle : (shrinkingBump (d := d) (n + N)).rOut ≤ δ := hN (n + N) (Nat.le_add_left _ _)
    exact (hφ_sup (n + N)).trans <|
      (Metric.cthickening_subset_of_subset (shrinkingBump (d := d) (n + N)).rOut hu_sub).trans <|
        (Metric.cthickening_mono hle K).trans hδΩ
  ·
    have hψ_fun_global :
        Tendsto
          (fun n => eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) volume)
          atTop (nhds 0) := by
      simpa [ψ, Function.comp_def] using hφ_fun.comp (tendsto_add_atTop_nat N)
    have hψ_fun_nonneg :
        ∀ n,
          (0 : ℝ≥0∞) ≤ eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) (volume.restrict Ω) :=
      fun _ => bot_le
    have hψ_fun_bound :
        ∀ n,
          eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) (volume.restrict Ω) ≤
            eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal p) volume :=
      fun n =>
        eLpNorm_mono_measure (f := fun x => ψ n x - u x) Measure.restrict_le_self
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hψ_fun_global hψ_fun_nonneg hψ_fun_bound
  · intro i
    have hψ_grad_global :
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) volume)
          atTop (nhds 0) := by
      simpa [ψ, Function.comp_def] using (hφ_grad i).comp (tendsto_add_atTop_nat N)
    have hψ_grad_nonneg :
        ∀ n,
          (0 : ℝ≥0∞) ≤
            eLpNorm
              (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) (volume.restrict Ω) :=
      fun _ => bot_le
    have hψ_grad_bound :
        ∀ n,
          eLpNorm
              (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) (volume.restrict Ω) ≤
            eLpNorm
              (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
              (ENNReal.ofReal p) volume :=
      fun n =>
        eLpNorm_mono_measure
          (f := fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
          Measure.restrict_le_self
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hψ_grad_global hψ_grad_nonneg hψ_grad_bound
end DeGiorgi
