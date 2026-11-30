-- Prove2me | Theorems.hex_2e.hex_1f.Thm_PositivityTheory_Xgp_c_bm_exists_period_form_const
-- name    : PositivityTheory.Xgp.c_bm_exists_period.form_const
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:33:31.344645+00:00
-- url     : https://prove2.me/theorems/2e1f322b-7767-52ba-8351-87736f7c9c59
-- title:
--   c bm exists period: form const
-- statement:
--   The c bm exists period construction uses the form const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ExistsPeriodOfFrames.lean#L121-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ExistsPeriodOfFrames.lean#L121-L156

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

theorem PositivityTheory.Xgp.c_bm_exists_period.form_const {D : Datum H} {ty : Fin g → (E →+* ℂ)} {P P' : D.La →+ (Fin g → ℂ)} (hP : IsPeriod D ty P)
    (hP' : IsPeriod D ty P') {G G' : Matrix (Fin g) (Fin g) ℂ} (hE : ∀ x y, (hermForm G (P x) (P y)).im = D.EF x y)
    (hE' : ∀ x y, (hermForm G' (P' x) (P' y)).im = D.EF x y) (x y : D.La) (s : E →+* ℂ) :
    hermForm G (Pr ty s *ᵥ P x) (Pr ty s *ᵥ P y) - starRingEnd ℂ (hermForm G
      (Pr ty (ComplexEmbedding.conjugate s) *ᵥ P x) (Pr ty (ComplexEmbedding.conjugate s) *ᵥ P y)) =
    hermForm G' (Pr ty s *ᵥ P' x) (Pr ty s *ᵥ P' y) - starRingEnd ℂ (hermForm G'
      (Pr ty (ComplexEmbedding.conjugate s) *ᵥ P' x) (Pr ty (ComplexEmbedding.conjugate s) *ᵥ P' y)) := by sorry
