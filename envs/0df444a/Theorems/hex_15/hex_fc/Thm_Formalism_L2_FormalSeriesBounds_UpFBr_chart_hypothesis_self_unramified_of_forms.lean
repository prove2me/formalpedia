-- Prove2me | Theorems.hex_15.hex_fc.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_chart_hypothesis_self_unramified_of_forms
-- name    : Formalism.L2.FormalSeriesBounds.UpFBr.chart_hypothesis_self_unramified_of_forms
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:53:37.84817+00:00
-- url     : https://prove2.me/theorems/15fc4106-d097-5234-bda0-1a752a00c5d7
-- title:
--   Up FBr: chart hypothesis self unramified of forms
-- statement:
--   The Up FBr construction uses the chart hypothesis self unramified of forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieUpFBrSfI.lean#L286-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieUpFBrSfI.lean#L286-L290

import Definitions.hex_f9.hex_51.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrSf
import Definitions.hex_5f.hex_46.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrSfI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr
open Formalism.IncomingBounds CharacteristicFromRanks ValuationFitting
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.L2.Pj NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)]

theorem Formalism.L2.FormalSeriesBounds.UpFBr.chart_hypothesis_self_unramified_of_forms (hUp : ∀ (p : ℕ) [Fact p.Prime], UpFSt p) (hPlace : Pl.PlaceCriterionOfIdempotent) (hGeo : GeoJA3St Xo c) :
    CharacterHypothesisSelfUnramified Xo c := by sorry
