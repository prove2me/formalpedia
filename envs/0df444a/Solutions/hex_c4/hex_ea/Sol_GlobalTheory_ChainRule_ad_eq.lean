-- Prove2me | solution 1 for GlobalTheory.ChainRule.ad_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:59:14.389442+00:00
-- url     : https://prove2.me/submissions/276ac615-9b4c-4366-a2ca-6ae3cca527f3

import Mathlib
import Definitions.hex_69.hex_17.Def_Development_AbelianVarietyTheory_Definitions_Jets_ExistsSecTieFOfTies
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_98.hex_1c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ConjNeSelfOfCM
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_40.hex_a4.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_JetSubstPSEqJetMap
import Definitions.hex_34.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralChartDirectionsAreEigenvectors
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_7e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThreePointSeriesExponentialOfDefect
import Definitions.hex_7c.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NabValPullbackMonomial
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_c4.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HarmonicValueNormalisedPullbackChainRule
import Theorems.hex_59.hex_a5.Thm_GlobalTheory_ChainRule_sg_jpt
import Theorems.hex_27.hex_a9.Thm_GlobalTheory_ChainRule_gm_sg
import Theorems.hex_59.hex_ef.Thm_GlobalTheory_ChainRule_val_pe
import Theorems.hex_a7.hex_18.Thm_GlobalTheory_ChainRule_okX
import Theorems.hex_17.hex_e3.Thm_GlobalTheory_ChainRule_okA
import Theorems.hex_c3.hex_79.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpGD_val_scale__ccfcdc1cfe51
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.QForm Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.ExpBijectiveUniformisation Formalism.MainNotions.ModuliIntegralCharts.H1.GSt
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (colM dAct)
open GlobalTheory GlobalTheory.ChainRule
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.ExpGF
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l} [StarRing (𝓞 E)]
variable {S : Type} [CommRing S] [Algebra c.F S] [Algebra ℚ S] {y : FrPt Xo c S} (C : ChartAt Xo c y) (m : ℕ)
variable {m} {z : (jO y C.d m 1).left}
variable {J : ((jO y C.d m 1).left ⟶ Xo.univ.t.G.left) → Xo.univ.t.PP.L.ι}
variable (hJ : Good Xo.univ.t.PP.L z J)
include hJ
namespace GlobalTheory.ChainRule
theorem _root_.solution (β : 𝓞 E) (wL : ExpGC.AdTy Xo β) (hrel : ExpGD.AdRel C β wL) (a b : 𝓞 E) :
    (val wL (lift (px C m a) (px C m b)).left z J * ea C z J (β * a) b).val =
      jv C m z (ev ![C.B.A.act a, C.B.A.act b] (C.B.ad β)) * (ea C z J a (H.bar β * b)).val := by
  obtain ⟨u, hu, hc⟩ := hrel m
  have v := val_corr hJ hc (sg C m ![a, b]).left
  have p₀ : sg C m ![a, b] ≫ jpt y C.d C.x m 0 = px C m a := sg_jpt C m _ _
  have p₁ : sg C m ![a, b] ≫ jpt y C.d C.x m 1 = px C m b := sg_jpt C m _ _
  have q₁ := val_pe C hJ ![a, b] (β * a) b _ _ (okA C _ 0 β a rfl) (okX C _ 1 b rfl)
  have q₂ := val_pe C hJ ![a, b] a (H.bar β * b) _ _ (okX C _ 0 a rfl) (okA C _ 1 (H.bar β) b rfl)
  rw [ExpGD.val_scale' _ _ _ _ _ _ _ hJ, val_mul hJ, val_pull hJ, ← Over.comp_left, comp_lift, p₀, p₁, q₁, q₂] at v
  have e : (fun i => C.B.A.act (![a, b] i)) = ![C.B.A.act a, C.B.A.act b] := by
    funext i; fin_cases i <;> rfl
  rw [← e, ← gm_sg C _ _ u hu]
  exact congrArg Units.val v
end GlobalTheory.ChainRule
