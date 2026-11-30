-- Prove2me | Theorems.hex_1b.hex_0f.Thm_GlobalTheory_Reg_PChartModel_map_B_mem
-- name    : GlobalTheory.Reg.PChartModel.map_B_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:09:42.766168+00:00
-- url     : https://prove2.me/theorems/1b0f3926-b6f8-4d62-8f12-069f9d9dad57
-- title:
--   PChart Model: map B mem
-- statement:
--   The PChart Model construction uses the map B mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/RegularCharts/NotFamConstZero.lean#L41-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/RegularCharts/NotFamConstZero.lean#L41-L61

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_b4.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_NotFamConstZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.PChartModel
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}

theorem GlobalTheory.Reg.PChartModel.map_B_mem (P : PChart Xo c β) {L : Type} [Field L] [Algebra c.F L] (W : ValuationSubring L)
    (hO : ∀ a : O, algebraMap c.F L (β a) ∈ W) (e : P.Ω) (ψ : P.R e →ₐ[c.F] L)
    (hg : ∀ g : P.R e, (g : P.Ω) ∈ P.gens → ψ g ∈ W) {x : P.Ω} (hx : x ∈ P.B) :
    ψ ⟨x, mem_R_of_mem_B P e hx⟩ ∈ W := by sorry
