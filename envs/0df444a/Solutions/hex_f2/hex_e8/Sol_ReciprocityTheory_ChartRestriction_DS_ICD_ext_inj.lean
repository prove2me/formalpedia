-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ICD.ext_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:27:00.735513+00:00
-- url     : https://prove2.me/submissions/ff8ad93a-47a2-43f9-a4da-db1ffe0611c7

import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_ff.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_InfCharDataA
import Theorems.hex_21.hex_a7.Thm_ReciprocityTheory_ChartRestriction_DS_ICD_ext_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.ICD
variable {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  {C₁ : Submodule ℂ H₁} [C₁.HasOrthogonalProjection] {C₂ : Submodule ℂ H₂}
namespace ReciprocityTheory.ChartRestriction.DS.ICD
theorem _root_.solution (U : C₁ ≃ₗᵢ[ℂ] C₂) {v w : H₁} (hv : v ∈ C₁) (hw : w ∈ C₁) (h : ext U v = ext U w) : v = w := by
  rw [ext_apply U v hv, ext_apply U w hw] at h
  have := U.injective (Subtype.ext h)
  exact congrArg Subtype.val this
end ReciprocityTheory.ChartRestriction.DS.ICD
