-- Prove2me | solution 1 for Auto.normSq_signedSum_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:40:19.828539+00:00
-- url     : https://prove2.me/submissions/cac06fcd-5a7d-43b6-a0b3-e2a61800cd7e

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Theorems.hex_c6.hex_9e.Thm_Auto_continuous_hilbertKernel
public import Theorems.hex_35.hex_94.Thm_Auto_sq_integral_weighted_le
public import Theorems.hex_26.hex_00.Thm_Auto_norm_signedSum_le
public import Theorems.hex_ae.hex_96.Thm_Auto_continuous_phaseSum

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
theorem _root_.solution {N : ℕ} (f : Fin N → α → ℂ) (m : Fin N) (x : α) :
    ‖signedSum f m x‖ ^ 2
      ≤ hilbertKernelL1 N *
          ∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ‖phaseSum f θ x‖ ^ 2 := by
  have h1 := norm_signedSum_le f m x
  have h2 := sq_integral_weighted_le (w := fun θ ↦ |hilbertKernel N θ|)
    (g := fun θ ↦ ‖phaseSum f θ x‖) ((continuous_hilbertKernel N).abs)
    ((continuous_phaseSum f x).norm) fun θ ↦ abs_nonneg _
  calc ‖signedSum f m x‖ ^ 2
      ≤ (∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ‖phaseSum f θ x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ hilbertKernelL1 N *
          ∫ θ in (0:ℝ)..1, |hilbertKernel N θ| * ‖phaseSum f θ x‖ ^ 2 := h2
end Auto
