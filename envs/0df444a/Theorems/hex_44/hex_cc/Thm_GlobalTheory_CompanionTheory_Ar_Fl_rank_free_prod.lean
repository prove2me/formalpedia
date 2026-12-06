-- Prove2me | Theorems.hex_44.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_Fl_rank_free_prod
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.rank_free_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:05:26.304682+00:00
-- url     : https://prove2.me/theorems/44ccb087-8eb5-5d74-a93a-5985dea4f941
-- title:
--   Fl: rank free prod
-- statement:
--   The Fl construction uses the rank free prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsOrthogonalLocalBasisExtension.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/ExistsOrthogonalLocalBasisExtension.lean#L14-L20

import Definitions.hex_4f.hex_f9.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_AlgebraMapIntegralCoeffsRaw
import Definitions.hex_11.hex_48.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsOrthogonalLocalBasisExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CompanionTheory.Ar.Fl.rank_free_prod (L : Type) [AddCommGroup L] [Module (𝓞 E) L] (p : ℕ) :
    Module.rank (𝓞 E) ((Fin p → 𝓞 E) × L) = p + Module.rank (𝓞 E) L := by sorry
