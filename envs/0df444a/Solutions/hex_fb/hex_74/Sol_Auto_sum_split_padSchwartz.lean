-- Prove2me | solution 1 for Auto.sum_split_padSchwartz
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:15:35.863776+00:00
-- url     : https://prove2.me/submissions/6a5791c9-3578-424d-b530-15f057ffbfdc

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
public import Theorems.hex_7e.hex_b9.Thm_Auto_sum_split_residues
public import Theorems.hex_70.hex_84.Thm_Auto_padSchwartz_coe

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap ComplexConjugate
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    {β : Type*} [AddCommMonoid β] (T : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) → β) :
    (∑ j : Fin N, T (f j))
      = ∑ r ∈ Finset.range 11, ∑ m ∈ Finset.range (classSize N r),
          T (padSchwartz f (r + 11 * m)) := by
  have h1 : (∑ j : Fin N, T (f j)) = ∑ j ∈ Finset.range N, T (padSchwartz f j) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ T (padSchwartz f j)) N]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [padSchwartz_coe]
  rw [h1]
  exact sum_split_residues (fun j ↦ T (padSchwartz f j))
end Auto
