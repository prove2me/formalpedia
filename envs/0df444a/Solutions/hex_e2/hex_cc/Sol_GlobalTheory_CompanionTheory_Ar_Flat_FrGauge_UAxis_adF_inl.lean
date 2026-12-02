-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis.adF_inl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T16:09:05.781636+00:00
-- url     : https://prove2.me/submissions/673e74f9-a95d-449e-bf57-17a38bfc0b8d

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_78.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientLineBundleGauge
import Definitions.hex_2c.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjointRelationGeneratorCorrStatement
import Definitions.hex_8d.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermJetLiftStatement
import Definitions.hex_76.hex_a1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermFunPf
import Definitions.hex_a3.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientGaugeUnit
import Theorems.hex_ee.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdTr_comp_psum
import Theorems.hex_dc.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdTr_sqPt_comp
import Theorems.hex_21.hex_76.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdTr_sqPt_fst
import Theorems.hex_5f.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdTr_sqPt_psum
import Theorems.hex_fd.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_AdTr_sqPt_snd
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_0a.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_psum
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.AdTr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X : Scheme.{0}} (t : SAB H X)
  {k : Type} [Field k] (x : Sp k ⟶ X)
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis
theorem _root_.solution {T : Over (Sp k)} (P R : T ⟶ GF t x) (a : 𝓞 E) (I : ULift.{0} (Finset (Fin 2))) :
    (lift P R).left ≫ adF t x a (Sum.inl I) =
      (psum (GF t x) ![P, R ≫ (Over.pullback x).map (t.act.act (H.bar a))] I.down).left := by
  show (lift P R).left ≫ (sqPt t x (psum t.G ![fst t.G t.G, snd t.G t.G ≫ t.act.act (H.bar a)] I.down)).left = _
  rw [sqPt_psum, ← Over.comp_left, comp_psum]
  refine congrArg (fun z => (psum (GF t x) z I.down).left) (funext fun i => ?_)
  fin_cases i
  · simp [sqPt_fst]
  · simp [sqPt_comp, sqPt_snd]
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.UAxis
