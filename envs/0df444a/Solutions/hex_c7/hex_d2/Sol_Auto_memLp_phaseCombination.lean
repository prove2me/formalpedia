-- Prove2me | solution 1 for Auto.memLp_phaseCombination
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:28:26.839458+00:00
-- url     : https://prove2.me/submissions/9a4586d1-2e7d-4e84-85f3-d7ceb45f7417

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW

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
    (hf : ∀ n, MemLp (f n) 4 μ) (c : Fin N → ℂ) :
    MemLp (fun x ↦ ∑ n, c n * f n x) 4 μ :=
  memLp_finsetSum _ fun n _ ↦ (hf n).const_mul (c n)
end Auto
