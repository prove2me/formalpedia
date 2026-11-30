-- Prove2me | Theorems.hex_39.hex_16.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lamex_tr_axis
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.Lamex.tr_axis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:54:17.214766+00:00
-- url     : https://prove2.me/theorems/3916c0bb-cd91-523f-ac25-506534e3ad17
-- title:
--   Lamex: tr axis
-- statement:
--   The Lamex construction uses the tr axis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientGaugeTransform.lean#L238-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/AbelianQuotientGaugeTransform.lean#L238-L246

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_41.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GeneratorRatioUnitExistsStatement
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_52.hex_41.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBPrim
import Definitions.hex_c4.hex_8f.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdSy
import Definitions.hex_e9.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeTransform
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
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
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermB Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun
variable {Xs Ys F : Scheme.{0}} {L : LB Xs} {M : LB Ys} {f : F ⟶ Xs} {g : F ⟶ Ys}
  (w : LB.Iso (L.pull f) (M.pull g)) {K : Type} [Fintype K] {Y₀ Y₁ : Scheme.{0}} {ε : K → ℤ}
include w

theorem GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.Lamex.tr_axis {φ₁ : K → (Y₁ ⟶ F)} {φL₁ : K → (Y₁ ⟶ Xs)} {φM₁ : K → (Y₁ ⟶ Ys)}
    {c₁ : LB.Gen (LB.LinComb L φL₁ ε)} {b₁ : LB.Gen (LB.LinComb M φM₁ ε)} {u₁ : Γ(Y₁, ⊤)ˣ}
    (h₁ : Tr w φ₁ φL₁ φM₁ ε c₁ b₁ u₁) (r : Y₀ ⟶ Y₁)
    (y : Y₀) (JL : (Y₀ ⟶ Xs) → L.ι) (JM : (Y₀ ⟶ Ys) → M.ι) (hL : Good L y JL) (hM : Good M y JM)
    (hc : val c₁ r y JL = 1) (hb : val b₁ r y JM = 1) (hP : ∏ i, wv w (r ≫ φ₁ i) y JL JM ^ ε i = 1) :
    gm r y ⊤ u₁ = 1 := by sorry
