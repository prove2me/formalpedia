-- Prove2me | solution 1 for Auto.integrable_sqFun_sq_mul_re
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:45:32.470411+00:00
-- url     : https://prove2.me/submissions/e2ed0253-29b2-4da2-b266-acb0928602bc

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_8b.hex_d5.Thm_Auto_integrable_bilinIntegrand
public import Theorems.hex_1a.hex_70.Thm_Auto_sqFun_sq_mul_re_eq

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
    (hf : ∀ n, MemLp (f n) 4 μ) (w : ℂ) (n n' : Fin N) :
    Integrable (fun x ↦ sqFun f x ^ 2 * (w * (f n x * conj (f n' x))).re) μ := by
  have h := ((integrable_bilinIntegrand hf n n').const_mul w).re
  exact h.congr (Filter.Eventually.of_forall fun x ↦ (sqFun_sq_mul_re_eq f w n n' x).symm)
end Auto
