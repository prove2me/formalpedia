-- Prove2me | solution 1 for Auto.le_bestConst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:37:55.223626+00:00
-- url     : https://prove2.me/submissions/343df84f-bc91-44db-94dc-a7d854954b9d

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_90.hex_12.Thm_Auto_phaseNorms_bddAbove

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
    (hf : ∀ n, MemLp (f n) 4 μ) (c : Fin N → ℂ) (hc : ∀ n, ‖c n‖ = 1) :
    nrm4 μ (fun x ↦ ∑ n, c n * f n x) ≤ bestConst μ f :=
  le_csSup (phaseNorms_bddAbove hf) ⟨c, hc, rfl⟩
end Auto
