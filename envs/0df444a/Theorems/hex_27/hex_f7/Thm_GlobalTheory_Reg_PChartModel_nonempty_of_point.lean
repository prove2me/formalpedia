-- Prove2me | Theorems.hex_27.hex_f7.Thm_GlobalTheory_Reg_PChartModel_nonempty_of_point
-- name    : GlobalTheory.Reg.PChartModel.nonempty_of_point
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:09:08.986473+00:00
-- url     : https://prove2.me/theorems/27f72802-bd6b-5282-b07d-b84290dc101a
-- title:
--   PChart Model: nonempty of point
-- statement:
--   The PChart Model construction uses the nonempty of point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/RegularCharts/NotFamConstZero.lean#L74-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/RegularCharts/NotFamConstZero.lean#L74-L106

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

theorem GlobalTheory.Reg.PChartModel.nonempty_of_point (hbc : FrBC Xo c) (y₀ : FrPt Xo c c.F)
    (hy : ∀ (T : CDVR) (io : c.F →+* T.Fr), letI := io.toAlgebra
      (∀ a : O, io (β a) ∈ Set.range (algebraMap T.V T.Fr)) →
      ∀ z : FrPt Xo c T.Fr, FrMap (Algebra.ofId c.F T.Fr) y₀ z → Integral T io z) :
    Nonempty (PChart Xo c β) := by sorry
