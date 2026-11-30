-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ChA.prj_mem_Wk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:38:42.46102+00:00
-- url     : https://prove2.me/submissions/5a5c41fb-0428-4dda-ba4a-7a473e91c601

import Definitions.hex_9a.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ExistsShortRealSpan
import Definitions.hex_fe.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PrjMemSpanC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ChA
namespace ReciprocityTheory.ChartRestriction.G.I2.ChA
theorem _root_.solution {dim : (E →+* ℂ) → ℕ} (σ : E →+* ℂ) (χ : ℕ → Vsp dim) {j k : ℕ} (h : j < k) :
    prj σ (χ j) ∈ Wk σ χ k := Submodule.subset_span ⟨j, h, rfl⟩
end ReciprocityTheory.ChartRestriction.G.I2.ChA
