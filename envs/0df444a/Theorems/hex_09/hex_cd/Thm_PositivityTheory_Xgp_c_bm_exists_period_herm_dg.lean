-- Prove2me | Theorems.hex_09.hex_cd.Thm_PositivityTheory_Xgp_c_bm_exists_period_herm_dg
-- name    : PositivityTheory.Xgp.c_bm_exists_period.herm_dg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:37:13.541056+00:00
-- url     : https://prove2.me/theorems/09cdd257-60f6-4b77-95e7-35722cd1c51b
-- title:
--   c bm exists period: herm dg
-- statement:
--   The c bm exists period construction uses the herm dg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ExistsPeriodOfFrames.lean#L98-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ExistsPeriodOfFrames.lean#L98-L114

import Mathlib
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_7c.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsPeriodMatrix
import Definitions.hex_5b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsContraction
import Definitions.hex_d7.hex_a3.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsPeriodOfFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_period
open GlobalTheory.PeriodChart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {g : ℕ}

theorem PositivityTheory.Xgp.c_bm_exists_period.herm_dg {ty : Fin g → (E →+* ℂ)} {G : Matrix (Fin g) (Fin g) ℂ} (hG : ∀ i k, ty i ≠ ty k → G i k = 0)
    (a : 𝓞 E) (z w : Fin g → ℂ) :
    hermForm G (dg ty a *ᵥ z) w = ∑ σ : E →+* ℂ, σ (a : E) * hermForm G (Pr ty σ *ᵥ z) (Pr ty σ *ᵥ w) := by sorry
