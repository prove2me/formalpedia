-- Prove2me | solution 1 for SeveralComplexVariables.norm_partialDeriv_le_of_slice
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:06:54.399043+00:00
-- url     : https://prove2.me/submissions/1ab51d7b-702d-4d2a-b246-9cbcdae3f348

module
public import Mathlib.Analysis.Complex.Liouville
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_ff.hex_27.Def_SeveralComplexVariables_CauchyEstimates

set_option autoImplicit true
@[expose] public section
public section
open Complex Function Metric Set
open scoped Classical
open SeveralComplexVariables
variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
omit [Fintype ι]
namespace SeveralComplexVariables
theorem _root_.solution {f : (ι → ℂ) → F} {z : ι → ℂ}
    (i : ι) {r M : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ (fun w => f (update z i w)) (closedBall (z i) r))
    (hM : ∀ w ∈ sphere (z i) r, ‖f (update z i w)‖ ≤ M) :
    ‖partialDeriv i f z‖ ≤ M / r :=
  Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    (hf.diffContOnCl_ball Subset.rfl) hM
end SeveralComplexVariables
