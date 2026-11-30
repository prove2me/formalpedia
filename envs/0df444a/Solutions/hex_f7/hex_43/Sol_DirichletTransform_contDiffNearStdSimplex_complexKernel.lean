-- Prove2me | solution 1 for DirichletTransform.contDiffNearStdSimplex_complexKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:08:57.718095+00:00
-- url     : https://prove2.me/submissions/7865d215-6c6b-4299-8efc-c042192ecc5c

module
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_7a.hex_3b.Def_Dirichlet_Complex_Parametric
public import Definitions.hex_61.hex_b8.Def_Dirichlet_Transform_Parametric

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]
namespace DirichletTransform
theorem _root_.solution
    {W : Set ((κ → ℂ) × (ι → ℂ))} (hWo : IsOpen W)
    {H : ((κ → ℂ) × (ι → ℂ)) → ℂ} (hH : AnalyticOnNhd ℂ H W)
    (z : κ → ℂ) (hW : ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
      (z, fun i => (u i : ℂ)) ∈ W) (N : ℕ) :
    ContDiffNearStdSimplex N (fun u => H (z, fun i => (u i : ℂ))) := by
  let e := fun u : ι → ℝ => (z, fun i => (u i : ℂ))
  have he : ContDiff ℝ N e := contDiff_const.prodMk (contDiff_pi.mpr fun i =>
    Complex.ofRealCLM.contDiff.comp (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).contDiff)
  exact ⟨e ⁻¹' W, hWo.preimage he.continuous, hW,
    (hH.contDiffOn_of_completeSpace.restrict_scalars ℝ).comp he.contDiffOn (fun _ h => h)⟩
end DirichletTransform
