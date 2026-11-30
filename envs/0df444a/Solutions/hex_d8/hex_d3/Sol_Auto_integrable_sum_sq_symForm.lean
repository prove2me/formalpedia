-- Prove2me | solution 1 for Auto.integrable_sum_sq_symForm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:26:25.053295+00:00
-- url     : https://prove2.me/submissions/bbf27c82-59e0-464d-82fc-09a215a1c7f2

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_95.hex_d8.Thm_Auto_integrable_symForm_mul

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
    (hf : ∀ n, MemLp (f n) 4 μ) :
    Integrable (fun x ↦ ∑ i, ∑ j, symForm f i j x ^ 2) μ := by
  have hx : ∀ x : α, (∑ i, ∑ j, symForm f i j x ^ 2)
      = ∑ i, ∑ j, symForm f i j x * symForm f i j x :=
    fun x ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      sq (symForm f i j x)
  rw [funext hx]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    integrable_symForm_mul hf i j i j
end Auto
