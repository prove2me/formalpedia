-- Prove2me | Theorems.hex_0d.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_jr_qq
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf.jr_qq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:59:15.431136+00:00
-- url     : https://prove2.me/theorems/0de5169c-f195-5859-be02-49674a766b11
-- title:
--   Ad Rel Pf: jr qq
-- statement:
--   The Ad Rel Pf construction uses the jr qq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientGaugeRelation.lean#L257-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientGaugeRelation.lean#L257-L265

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_74.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGermSubstitutionStatement
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PsJetTwistedSeriesOfLeOne
import Definitions.hex_2b.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeRelation
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X : Scheme.{0}} {t : SAB H X}
  {k : Type} [Field k] {x : Sp k ⟶ X} {d d' : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf.jr_qq (Q : AbQuot t x) (xm : ∀ m, jOG x d m 1 ⟶ t.G) (xB : ∀ m, jOG (𝟙 (Sp k)) d' m 1 ⟶ Q.tB.G)
    (Qs : Fin d' → PS k 1 d) (hq : ∀ m, fibPt t x (xm m) ≫ Q.q = homAt (𝟙 (Sp k)) (sub1 Qs m) ≫ xB m) (m : ℕ) :
    (jr t x xm m).left ≫ qq Q = (homAt (𝟙 (Sp k)) (sub2 Qs m)).left ≫
      (lift (jptG Q.tB (𝟙 (Sp k)) d' xB m (0 : Fin 2)) (jptG Q.tB (𝟙 (Sp k)) d' xB m (1 : Fin 2))).left := by sorry
