-- Prove2me | Theorems.hex_19.hex_00.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_val_pull1
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf.val_pull1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:10:31.282065+00:00
-- url     : https://prove2.me/theorems/1900eaac-d1c4-5891-a4af-9325037a4905
-- title:
--   Ad Rel Pf: val pull1
-- statement:
--   The Ad Rel Pf construction uses the val pull1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientGaugeRelation.lean#L269-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientGaugeRelation.lean#L269-L272

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_74.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGermSubstitutionStatement
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PsJetTwistedSeriesOfLeOne
import Definitions.hex_2b.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeRelation
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD

theorem GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf.val_pull1 {X Y Y' : Scheme.{0}} {L : LB X} {K : Type} [Fintype K] {z : Y'} {J : (Y' ⟶ X) → L.ι}
    (hJ : Good L z J) {φ : K → (Y ⟶ X)} {ε : K → ℤ} (c : LB.Gen (LB.LinComb L φ ε)) (h : Y' ⟶ Y) :
    val (LB.pullGen L φ ε c h) (𝟙 Y') z J = val c h z J := by sorry
