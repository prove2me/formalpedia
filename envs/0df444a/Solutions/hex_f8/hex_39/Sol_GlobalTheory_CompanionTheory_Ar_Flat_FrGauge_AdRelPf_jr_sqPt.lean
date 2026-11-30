-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf.jr_sqPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:27:44.314451+00:00
-- url     : https://prove2.me/submissions/707f0f22-6368-4fbf-9a40-ddaf8d03db53

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_74.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGermSubstitutionStatement
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_cc.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PsJetTwistedSeriesOfLeOne
import Definitions.hex_2b.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeRelation
import Theorems.hex_02.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_fib_ext
import Theorems.hex_eb.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_fibPt_fst
import Theorems.hex_e5.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdRelPf_jr_sq
import Theorems.hex_cf.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_fibPt_fst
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
theorem _root_.solution (xm : ∀ m, jOG x d m 1 ⟶ t.G) (m : ℕ) (a : t.G ⊗ t.G ⟶ t.G) :
    jr t x xm m ≫ sqPt t x a =
      fibPt t x (lift (jptG t x d xm m (0 : Fin 2)) (jptG t x d xm m (1 : Fin 2)) ≫ a) := by
  refine fib_ext t x ?_
  rw [fibPt_fst, Over.comp_left, Over.comp_left, Category.assoc, ← jr_sq]
  show _ ≫ (toF t x _ _).left ≫ _ = _
  rw [Category.assoc]
  congr 1
  exact pullback.lift_fst _ _ _
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdRelPf
