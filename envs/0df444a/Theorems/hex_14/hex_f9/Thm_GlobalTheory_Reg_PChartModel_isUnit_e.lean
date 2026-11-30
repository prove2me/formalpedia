-- Prove2me | Theorems.hex_14.hex_f9.Thm_GlobalTheory_Reg_PChartModel_isUnit_e
-- name    : GlobalTheory.Reg.PChartModel.isUnit_e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:36:53.969658+00:00
-- url     : https://prove2.me/theorems/14f9c1b6-66bb-47b9-a1eb-a83f26ce68aa
-- title:
--   PChart Model: is Unit e
-- statement:
--   The PChart Model construction uses the is Unit e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/RegularCharts/NotFamConstZero.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/RegularCharts/NotFamConstZero.lean#L24-L27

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

theorem GlobalTheory.Reg.PChartModel.isUnit_e (P : PChart Xo c β) {e : P.Ω} (he : e ∈ P.es) :
    IsUnit (⟨e, mem_R_of_mem_B P e (P.es_mem e he).2⟩ : P.R e) := by sorry
