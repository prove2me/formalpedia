-- Prove2me | Theorems.hex_1b.hex_33.Thm_GlobalTheory_T_exists_chart_of_open_immersion_image
-- name    : GlobalTheory.T.exists_chart_of_open_immersion_image
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:02:03.847858+00:00
-- url     : https://prove2.me/theorems/1b3383f1-7531-5999-b7b6-3cb9a1f8608f
-- title:
--   T: exists chart of open immersion image
-- statement:
--   The T construction uses the exists chart of open immersion image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsChartOfOpenImmersionImageStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsChartOfOpenImmersionImageStatement.lean#L11-L12

import Mathlib
import Definitions.hex_27.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartOfOpenImmersionImage
import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_1a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsChartOfOpenImmersionImageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.Reg GlobalTheory.FlagMod
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_chart_of_open_immersion_image : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O O' : Type} [CommRing O] [CommRing O'] {β : O →+* c.F} {β' : O' →+* c.F} (Y : Model Xo c β) (Y' : Model Xo c β') (v : Y'.X ⟶ Y.X), IsOpenImmersion v → Nonempty (SABMap Y'.t Y.t v) → ∀ (M' : MChart Y') (y : Y'.X), y ∈ M'.U → ∃ M : MChart Y, v y ∈ M.U := by sorry
