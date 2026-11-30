-- Prove2me | solution 1 for Auto.bestConst_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:43:50.298641+00:00
-- url     : https://prove2.me/submissions/5a799574-0e6e-4119-94db-8b494ecf6c7f

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_a2.hex_78.Thm_Auto_nrm4_nonneg
public import Theorems.hex_dd.hex_1c.Thm_Auto_le_bestConst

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
    (hf : ∀ n, MemLp (f n) 4 μ) : 0 ≤ bestConst μ f :=
  le_trans (nrm4_nonneg _ _) (le_bestConst hf (fun _ ↦ 1) fun _ ↦ norm_one)
end Auto
