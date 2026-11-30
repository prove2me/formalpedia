-- Prove2me | solution 1 for Auto.integrable_quadruple
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:24:38.879201+00:00
-- url     : https://prove2.me/submissions/04e48557-04df-43be-9587-a36bd5637d6e

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_33.hex_7f.Thm_Auto_memLp_two_mul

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
    (hf : ∀ n, MemLp (f n) 4 μ) (i j k l : Fin N) :
    Integrable (fun x ↦ f i x * f j x * conj (f k x * f l x)) μ :=
  (memLp_two_mul hf i j).integrable_mul (memLp_two_mul hf k l).star
end Auto
