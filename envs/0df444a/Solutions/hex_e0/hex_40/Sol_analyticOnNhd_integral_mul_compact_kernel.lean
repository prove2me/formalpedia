-- Prove2me | solution 1 for analyticOnNhd_integral_mul_compact_kernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:20:00.672051+00:00
-- url     : https://prove2.me/submissions/8fdc5655-8dcb-4612-8a3a-5c3835f57e9c

module
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Definitions.hex_00.hex_be.Def_SeveralComplexVariables_ContourIntegral
public import Theorems.hex_24.hex_90.Thm_DifferentiableOn_analyticOnNhd_finiteDimensional
public import Theorems.hex_8a.hex_c3.Thm_Differentiable_analyticOnNhd_finiteDimensional


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Filter Metric Set
open scoped Topology
public section
variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace α] [TopologicalSpace α]
  [BorelSpace α] [T2Space α]
theorem _root_.solution
    {μ : Measure α} {K : Set α} (hK : IsCompact K)
    {g : α → ℂ} (hg : IntegrableOn g K μ)
    {γ : α → ℂ} (hγ : ContinuousOn γ K)
    {U : Set E} (hU : IsOpen U) {W : Set (E × ℂ)}
    {H : E × ℂ → ℂ} (hH : AnalyticOnNhd ℂ H W)
    (hW : ∀ x ∈ U, ∀ t ∈ K, (x, γ t) ∈ W) :
    AnalyticOnNhd ℂ (fun x => ∫ t in K, g t * H (x, γ t) ∂μ) U := by
  let : ProperSpace E := FiniteDimensional.proper ℂ E
  let D := fun (x : E) (t : α) =>
    (fderiv ℂ H (x, γ t)).comp (ContinuousLinearMap.inl ℂ E ℂ)
  have hc : ContinuousOn (fun p : E × α => H (p.1, γ p.2)) (U ×ˢ K) :=
    hH.continuousOn.comp
      (continuousOn_fst.prodMk (hγ.comp continuousOn_snd (fun _ hp => hp.2)))
      (fun p hp => hW p.1 hp.1 p.2 hp.2)
  have hD : ContinuousOn (fun p : E × α => D p.1 p.2) (U ×ˢ K) :=
    (hH.fderiv.continuousOn.comp
      (continuousOn_fst.prodMk (hγ.comp continuousOn_snd (fun _ hp => hp.2)))
      (fun p hp => hW p.1 hp.1 p.2 hp.2)).clm_comp continuousOn_const
  have hslice {x : E} (hx : x ∈ U) : ContinuousOn (fun t => H (x, γ t)) K :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hx, ht⟩)
  apply DifferentiableOn.analyticOnNhd_finiteDimensional _ hU
  intro x hx
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall x r).prod hK).bddAbove_image
    (hD.mono (Set.prod_mono hball Subset.rfl)).norm
  apply (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := μ.restrict K) (F := fun x t => g t * H (x, γ t))
    (F' := fun x t => g t • D x t) (bound := fun t => ‖g t‖ * M)
    (closedBall_mem_nhds x hr) ?_ (hg.mul_continuousOn (hslice hx) hK) ?_ ?_
    (hg.norm.mul_const M) ?_).differentiableAt.differentiableWithinAt
  · filter_upwards [hU.mem_nhds hx] with y hy
    exact (hg.mul_continuousOn (hslice hy) hK).aestronglyMeasurable
  · exact hg.aestronglyMeasurable.smul
      ((hD.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨hx, ht⟩)).aestronglyMeasurable hK.measurableSet)
  · filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
    intro y hy
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hM ⟨(y, t), ⟨hy, ht⟩, rfl⟩) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem hK.measurableSet] with t ht
    intro y hy
    exact (((hH _ (hW y (hball hy) t ht)).differentiableAt.hasFDerivAt).comp y
      (hasFDerivAt_prodMk_left (𝕜 := ℂ) y (γ t))).const_mul (g t)
