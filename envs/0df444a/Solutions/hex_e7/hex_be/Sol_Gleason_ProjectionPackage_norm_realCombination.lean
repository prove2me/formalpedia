-- Prove2me | solution 1 for Gleason.ProjectionPackage.norm_realCombination
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:45:46.210906+00:00
-- url     : https://prove2.me/submissions/6eaa3daa-79eb-4064-b7f9-eaa3611ebf77

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Theorems.hex_42.hex_24.Thm_Gleason_colMatrix_apply
attribute [local simp] Gleason.colMatrix_apply

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)
namespace Gleason.ProjectionPackage
theorem _root_.solution {k : ℕ} {e : Fin k → EuclideanSpace ℂ (Fin N)}
    (he : Orthonormal ℂ e) {x : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ = 1) :
    ‖realCombination e x‖ = 1 := by
  have hsq : ‖realCombination e x‖ ^ 2 = 1 := by
    rw [← @inner_self_eq_norm_sq ℂ, realCombination, he.inner_sum]
    have hc : ∑ i, conj ((x i : ℝ) : ℂ) * ((x i : ℝ) : ℂ) = ((∑ i, x i ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.conj_ofReal, sq]
    rw [hc]
    change ((∑ i, x i ^ 2 : ℝ) : ℂ).re = 1
    rw [Complex.ofReal_re]
    have hx2 := hx
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hx2
    simpa [Real.norm_eq_abs, sq_abs] using hx2
  have := norm_nonneg (realCombination e x)
  nlinarith
end Gleason.ProjectionPackage
