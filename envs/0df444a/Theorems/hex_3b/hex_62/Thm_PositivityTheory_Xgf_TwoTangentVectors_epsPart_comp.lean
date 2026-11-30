-- Prove2me | Theorems.hex_3b.hex_62.Thm_PositivityTheory_Xgf_TwoTangentVectors_epsPart_comp
-- name    : PositivityTheory.Xgf.TwoTangentVectors.epsPart_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:56:02.049936+00:00
-- url     : https://prove2.me/theorems/3b62a635-43c1-5def-a9f5-97dd19380566
-- title:
--   Two Tangent Vectors: eps Part comp
-- statement:
--   The Two Tangent Vectors construction uses the eps Part comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GDerivLin.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/SesquilinearFractions/GDerivLin.lean#L24-L33

import Definitions.hex_21.hex_bc.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_RetractionTwoProjectionOne
import Definitions.hex_d0.hex_f1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartX
import Definitions.hex_0a.hex_2a.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_GDerivLin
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
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.TwoTangentVectors
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] (x : Sp ℂ ⟶ X)

theorem PositivityTheory.Xgf.TwoTangentVectors.epsPart_comp {Y : Scheme.{0}} (χ : D2 →+* DualNumber ℂ) (F : Spec (CommRingCat.of D2) ⟶ Y) (U : Y.Opens)
    (hF : ⊤ ≤ F ⁻¹ᵁ U) (f : Γ(Y, U)) : ∀ (φ : Sp (DualNumber ℂ) ⟶ Y) (hφ : φ = spMap χ ≫ F) (h : ⊤ ≤ φ ⁻¹ᵁ U),
      epsPart φ U h f = (χ ((Scheme.ΓSpecIso (CommRingCat.of D2)).hom.hom ((F.appLE U ⊤ hF).hom f))).snd := by sorry
