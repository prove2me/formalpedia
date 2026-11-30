-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf.jr_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:08:35.985111+00:00
-- url     : https://prove2.me/submissions/8d4ac674-4113-44f9-8150-724b4e73d8ca

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_74.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGermSubstitutionStatement
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PsJetTwistedSeriesOfLeOne
import Definitions.hex_2b.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeRelation
import Theorems.hex_eb.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_fibPt_fst
import Theorems.hex_cf.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_fibPt_fst
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X : Scheme.{0}} (t : SAB H X)
  {k : Type} [Field k] (x : Sp k ⟶ X) {d : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf
theorem _root_.solution (xm : ∀ m, jOG x d m 1 ⟶ t.G) (m : ℕ) :
    (jr t x xm m).left ≫ sqMap t x =
      (lift (jptG t x d xm m (0 : Fin 2)) (jptG t x d xm m (1 : Fin 2))).left := by
  have h : jrX t x xm m ≫ lift (sqPr t x (fst _ _)) (sqPr t x (snd _ _)) =
      lift (jptG t x d xm m (0 : Fin 2)) (jptG t x d xm m (1 : Fin 2)) := by
    rw [comp_lift]
    congr 1
    · apply Over.OverMorphism.ext
      show (jr t x xm m).left ≫ (fst (GF t x) (GF t x)).left ≫ pullback.fst t.G.hom x = _
      rw [← Category.assoc, ← Over.comp_left, jr, lift_fst, fibPt_fst]
    · apply Over.OverMorphism.ext
      show (jr t x xm m).left ≫ (snd (GF t x) (GF t x)).left ≫ pullback.fst t.G.hom x = _
      rw [← Category.assoc, ← Over.comp_left, jr, lift_snd, fibPt_fst]
  exact congrArg (fun f => f.left) h
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf
