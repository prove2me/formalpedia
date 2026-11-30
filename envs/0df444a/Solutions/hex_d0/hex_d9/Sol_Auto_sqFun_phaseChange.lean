-- Prove2me | solution 1 for Auto.sqFun_phaseChange
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:59:53.232962+00:00
-- url     : https://prove2.me/submissions/0290b40b-7fd1-4570-8143-114b3d3e4406

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_26.hex_9a.Thm_Auto_sqFun_phase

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
omit [MeasurableSpace α]
namespace Auto
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (c : Fin N → ℂ)
    (hc : ∀ n, ‖c n‖ = 1) (x : α) : sqFun (phaseChange f c) x = sqFun f x :=
  sqFun_phase f c hc x
end Auto
