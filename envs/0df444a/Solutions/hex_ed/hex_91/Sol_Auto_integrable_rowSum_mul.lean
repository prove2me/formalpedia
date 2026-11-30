-- Prove2me | solution 1 for Auto.integrable_rowSum_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:20:51.627844+00:00
-- url     : https://prove2.me/submissions/0d21cb3c-5e26-46d6-a254-df1c401c1fd4

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_18.hex_62.Thm_Auto_rowSum_eq_sum_symForm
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
    (hf : ∀ n, MemLp (f n) 4 μ) (i j : Fin N) :
    Integrable (fun x ↦ rowSum f i x * rowSum f j x) μ := by
  have hexp : ∀ x : α, rowSum f i x * rowSum f j x
      = ∑ a, ∑ b, symForm f i a x * symForm f j b x := by
    intro x
    rw [rowSum_eq_sum_symForm, rowSum_eq_sum_symForm, Finset.sum_mul_sum]
  rw [funext hexp]
  exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_symForm_mul hf i a j b
end Auto
