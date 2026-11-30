-- Prove2me | Theorems.hex_23.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lamex_unit_second_axis_eq_one
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.Lamex.unit_second_axis_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:55:11.006509+00:00
-- url     : https://prove2.me/theorems/23c3df3f-48d0-5acd-9907-7cbb0bfa6ad1
-- title:
--   Lamex: unit second axis eq one
-- statement:
--   The Lamex construction uses the unit second axis eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientGaugeTransform.lean#L382-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientGaugeTransform.lean#L382-L413

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_41.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GeneratorRatioUnitExistsStatement
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_52.hex_41.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPrim
import Definitions.hex_c4.hex_8f.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdSy
import Definitions.hex_e9.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeTransform
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.Lamex
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermB Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun Formalism.MainNotions.ModuliIntegralCharts.H1.FrRatio
open ReciprocityTheory.ChartRestriction.G.DVR (pullGen_isGen)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {X : Scheme.{0}}
  {t : SAB H X} {k : Type} [Field k] {x : Sp k ⟶ X} {Q : AbQuot t x} {d d' : ℕ}
  (g : GermAt t x d) (gB : GermAt Q.tB (𝟙 (Sp k)) d')
  (w : LB.Iso (t.PP.L.pull (pullback.fst t.G.hom x)) (Q.tB.PP.L.pull Q.q.left)) (Qs : Fin d' → PS k 1 d)
variable {g gB Qs}

theorem GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.Lamex.unit_second_axis_eq_one (hQ : ∀ i, MvPowerSeries.constantCoeff (Qs i) = 0) (m : ℕ) (U : (Jet k (Fin 2 × Fin d) m)ˣ)
    (h : TrG g gB w Qs m (unitΓ U⁻¹)) : jAx1 k d m (U : Jet k (Fin 2 × Fin d) m) = 1 := by sorry
