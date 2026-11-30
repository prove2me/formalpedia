-- Prove2me | solution 1 for Auto.continuous_bigVphase_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:16:05.571989+00:00
-- url     : https://prove2.me/submissions/eef9f98d-77d6-4d83-9ae9-8b351c75a069

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_b1.hex_47.Thm_Auto_sum_sum_symForm
public import Theorems.hex_0d.hex_67.Thm_Auto_symForm_phaseFamily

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
theorem _root_.solution {N : ℕ} {β : Type*} [TopologicalSpace β]
    (f : Fin N → β → ℂ) (hf : ∀ n, Continuous (f n)) (θ : ℝ) :
    Continuous fun x ↦ bigVphase f θ x := by
  have hterm : ∀ i j : Fin N, Continuous fun x ↦ symForm (phaseFamily f θ) i j x := by
    intro i j
    have hpt : ∀ x : β, symForm (phaseFamily f θ) i j x
        = -(((i : ℤ) - (j : ℤ)).sign : ℝ) *
            (eZ ((i : ℤ) - (j : ℤ)) θ * (f i x * conj (f j x))).im :=
      fun x ↦ symForm_phaseFamily f θ i j x
    rw [funext hpt]
    exact continuous_const.mul
      (Complex.continuous_im.comp (continuous_const.mul ((hf i).mul ((hf j).star))))
  have hfun : (fun x ↦ bigVphase f θ x)
      = fun x ↦ ∑ i : Fin N, ∑ j : Fin N, symForm (phaseFamily f θ) i j x := by
    funext x
    rw [bigVphase, bigV, ← sum_sum_symForm]
  rw [hfun]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ hterm i j
end Auto
