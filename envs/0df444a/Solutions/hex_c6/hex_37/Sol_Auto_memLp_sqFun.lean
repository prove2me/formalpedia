-- Prove2me | solution 1 for Auto.memLp_sqFun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:49:32.073883+00:00
-- url     : https://prove2.me/submissions/fc9d598c-ee2d-41c7-94d1-3d0411a7ec59

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_e7.hex_79.Thm_Auto_e_zero
public import Theorems.hex_ba.hex_06.Thm_Auto_sqFun_nonneg
public import Theorems.hex_4b.hex_4e.Thm_Auto_symForm_self
attribute [local simp] Auto.e_zero
attribute [local simp] Auto.symForm_self

set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open MeasureTheory Complex Real intervalIntegral
open scoped ComplexConjugate
variable {α : Type*}
variable [MeasurableSpace α]
attribute [local instance] Auto.holderTriple_four_four_two
namespace Auto
theorem _root_.solution {N : ℕ} {μ : Measure α} {f : Fin N → α → ℂ}
    (hf : ∀ n, MemLp (f n) 4 μ) : MemLp (sqFun f) 4 μ := by
  have hsum : MemLp (fun x ↦ ∑ n, ‖f n x‖) 4 μ :=
    memLp_finsetSum _ fun n _ ↦ (hf n).norm
  have hmeas : AEStronglyMeasurable (fun x ↦ ∑ n, ‖f n x‖ ^ 2) μ := by
    have : ∀ n : Fin N, AEStronglyMeasurable (fun x ↦ ‖f n x‖ ^ 2) μ :=
      fun n ↦ (((hf n).aestronglyMeasurable).norm).pow 2
    have heq : (∑ n : Fin N, fun x ↦ ‖f n x‖ ^ 2) = fun x ↦ ∑ n, ‖f n x‖ ^ 2 := by
      funext x
      simp [Finset.sum_apply]
    rw [← heq]
    exact Finset.aestronglyMeasurable_sum _ fun n _ ↦ this n
  refine hsum.of_le (Real.continuous_sqrt.comp_aestronglyMeasurable hmeas)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sqFun_nonneg f x),
    Real.norm_of_nonneg (Finset.sum_nonneg fun n _ ↦ norm_nonneg _)]
  have h1 : (∑ n, ‖f n x‖ ^ 2) ≤ (∑ n, ‖f n x‖) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun n _ ↦ norm_nonneg _
  calc sqFun f x ≤ Real.sqrt ((∑ n, ‖f n x‖) ^ 2) := Real.sqrt_le_sqrt h1
    _ = ∑ n, ‖f n x‖ := Real.sqrt_sq (Finset.sum_nonneg fun n _ ↦ norm_nonneg _)
end Auto
