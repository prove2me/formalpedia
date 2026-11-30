-- Prove2me | solution 1 for GlobalTheory.Reg.PChartModel.not_covers_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:32:54.537838+00:00
-- url     : https://prove2.me/submissions/f64759af-e835-4b18-ae53-71e807a5a933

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
namespace GlobalTheory.Reg.PChartModel
theorem _root_.solution (P : PChart Xo c β) {J : Type} [IsEmpty J] (Q : J → PChart Xo c β) : ¬ Covers Q := by
  intro h
  obtain ⟨j, -⟩ := h P.Ω ⊤ (fun _ => trivial) P.yg
  exact isEmptyElim j
end GlobalTheory.Reg.PChartModel
