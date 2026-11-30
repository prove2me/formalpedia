-- Prove2me | solution 1 for SubAddEnt.condExpFirstK_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:17:39.319158+00:00
-- url     : https://prove2.me/submissions/10a92f4f-58ea-4aae-8355-d29f144fe38f

import Definitions.hex_06.hex_0e.Def_SLT_GaussianLSI_SubAddEnt_Basic
import Definitions.hex_11.hex_4c.Def_SLT_GaussianLSI_SubAddEnt_Decomposition

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
open SubAddEnt
variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
variable {μs : Fin n → Measure Ω} [∀ i, IsProbabilityMeasure (μs i)]
local notation "μˢ" => Measure.pi μs
omit [∀ i, IsProbabilityMeasure (μs i)]
namespace SubAddEnt
theorem _root_.solution (f : (Fin n → Ω) → ℝ) (x : Fin n → Ω) :
    condExpFirstK (μs := μs) 0 f x = ∫ z, f z ∂μˢ := by
  unfold condExpFirstK
  -- When k = 0, the condition j.val < 0 is false for all j, so we always pick y j
  -- Therefore f (fun j => if j.val < 0 then x j else y j) = f y
  have h : ∀ y : Fin n → Ω, f (fun j => if j.val < (0 : Fin (n + 1)).val then x j else y j) = f y := by
    intro y
    -- j.val < 0 is false for all j : Fin n, so if-then-else reduces to y j
    simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]
  simp only [h]
end SubAddEnt
