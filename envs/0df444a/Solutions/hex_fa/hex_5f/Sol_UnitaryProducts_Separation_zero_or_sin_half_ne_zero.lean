-- Prove2me | solution 1 for UnitaryProducts.Separation.zero_or_sin_half_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:25:09.706008+00:00
-- url     : https://prove2.me/submissions/b7e2446b-052e-4c07-b96e-0bf3835c5c70

module
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_24.hex_9d.Def_UnitaryProducts_Corrector_SeparatedFrameKernel

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ContDiff FourierTransform Manifold
open Complex MeasureTheory Set Filter Function
noncomputable section
open UnitaryProducts UnitaryProducts.Separation
namespace UnitaryProducts.Separation
theorem _root_.solution {x : ℝ}
    (hnr : ∀ n : ℤ, n ≠ 0 → x ≠ 2 * Real.pi * n) :
    x = 0 ∨ Real.sin (x / 2) ≠ 0 := by
  refine or_iff_not_imp_left.mpr fun hx hs ↦ ?_
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hs
  exact hnr n (fun h ↦ hx (by subst h; simp only [Int.cast_zero, zero_mul] at hn; linarith))
    (by linarith)
end UnitaryProducts.Separation
