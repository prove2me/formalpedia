-- Prove2me | solution 1 for Besicovitch.BesicovitchPairCondition.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:11:46.626609+00:00
-- url     : https://prove2.me/submissions/4e651bbe-60f4-4acc-94ab-c705a6842e9f

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Besicovitch
variable {X : Type*} [PseudoEMetricSpace X] {s t : Set X}
namespace Besicovitch
namespace BesicovitchPairCondition
theorem _root_.solution {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] {β γ : ℝ}
    (hβγ : β ≤ γ) (hβ : BesicovitchPairCondition Y β) : BesicovitchPairCondition Y γ := by
  intro μ hμ
  obtain ⟨τ, hτ, hβ⟩ := hβ μ hμ
  refine ⟨τ, hτ, fun scale hscale ↦ ?_⟩
  obtain ⟨δ, hδ, hβ⟩ := hβ scale hscale
  refine ⟨δ, hδ, fun e₁ e₂ he₁ he₂ he₁n he₂n hpos hlt hdensity ↦ ?_⟩
  apply hβ e₁ e₂ he₁ he₂ he₁n he₂n hpos hlt
  intro x hx r hr hrscale
  refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) (hdensity x hx r hr hrscale)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβγ (by norm_num)) hr.le
end BesicovitchPairCondition
end Besicovitch
