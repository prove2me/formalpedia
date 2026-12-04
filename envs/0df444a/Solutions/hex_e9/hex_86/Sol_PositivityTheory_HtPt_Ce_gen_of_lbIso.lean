-- Prove2me | solution 1 for PositivityTheory.HtPt.Ce.gen_of_lbIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:59:23.056743+00:00
-- url     : https://prove2.me/submissions/dba920a2-c9ba-49c7-9b85-120e62f150b2

import Definitions.hex_4d.hex_29.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Comp1PointPowerExpand
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Definitions.hex_5b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModelStatement
import Definitions.hex_cc.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetTrD
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_7e.hex_fe.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdLB
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_89.hex_97.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdLocal
import Definitions.hex_10.hex_74.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdUniv
import Definitions.hex_28.hex_38.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CbFrob
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Mathlib
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_e6.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_FnOfComp
import Definitions.hex_6d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueCharacterOfMul
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_54.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_NonzeroLocus
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Definitions.hex_7f.hex_2e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_IsPullbackWhisker
import Theorems.hex_d8.hex_99.Thm_PositivityTheory_HtPt_Ce_gm_gen
import Theorems.hex_5c.hex_fc.Thm_PositivityTheory_HtPt_Ce_alg_iso
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ce
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out.TLinPf
variable {X Y P : Scheme.{0}} {K : Type} [Fintype K]
namespace PositivityTheory.HtPt.Ce
theorem _root_.solution {A B : LB Y} (hA : A.IsLB) (hB : B.IsLB) (w : LB.Iso A B) (hw : w.IsGen) (a : LB.Gen A)
    (ha : a.IsGen) : ∃ b : LB.Gen B, b.IsGen := by
  have hw' : ∀ y p p' q q', y ∈ B.U p → y ∈ B.U p' → y ∈ A.U q → y ∈ A.U q' →
      gm (𝟙 Y) y (B.U p ⊓ A.U q) (w.s (p, q)) * gm (𝟙 Y) y _ (a.s q) =
        gm (𝟙 Y) y _ (B.g p p') * (gm (𝟙 Y) y (B.U p' ⊓ A.U q') (w.s (p', q')) * gm (𝟙 Y) y _ (a.s q')) := by
    intro y p p' q q' hp hp' hq hq'
    have hm : y ∈ B.U p ⊓ A.U q ⊓ (B.U p' ⊓ A.U q') := ⟨⟨hp, hq⟩, hp', hq'⟩
    have e1 := (gm_gen hw y (p, q) (p', q') ⟨hp, hq⟩ ⟨hp', hq'⟩).trans (congrArg (· * _) ((map_mul _ _ _).trans
      (congrArg₂ (· * ·) (gm_res _ y _ hm _) ((map_inv _ _).trans (congrArg (·⁻¹) (gm_res _ y _ hm _))))))
    refine (congrArg₂ (· * ·) e1 (gm_gen ha y q q' hq hq')).trans ?_
    exact alg_iso _ _ _ _
  have := fun p => glue_unit (B.U p) (fun q => B.U p ⊓ A.U q) (fun _ => inf_le_left) (fun y hy => by
      obtain ⟨q, hq⟩ := exists_chart hA y
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨q, hy, hq⟩)
    (fun q => @id (Γ(Y, B.U p ⊓ A.U q)ˣ) (w.s (p, q)) * res inf_le_right (a.s q)) (fun q q' y hy => by
      rw [map_mul, map_mul, gm_res _ _ _ hy.1, gm_res _ _ _ hy.2]
      refine (hw' y p p q q' hy.1.1 hy.1.1 hy.1.2 hy.2.2).trans ?_
      rw [gm_self hB (𝟙 Y) y hy.1.1, one_mul]
      rfl)
  choose b hb using this
  have hb' : ∀ y p q, y ∈ B.U p → y ∈ A.U q →
      gm (𝟙 Y) y _ (b p) = gm (𝟙 Y) y (B.U p ⊓ A.U q) (w.s (p, q)) * gm (𝟙 Y) y _ (a.s q) := fun y p q hp hq => by
    have hm : y ∈ B.U p ⊓ A.U q := ⟨hp, hq⟩
    rw [← gm_res (𝟙 Y) y inf_le_left hm, hb, map_mul, gm_res _ _ _ hm]
    rfl
  refine ⟨⟨b⟩, fun i j => unit_ext fun y hy => ?_⟩
  obtain ⟨q, hq⟩ := exists_chart hA y
  rw [map_mul, gm_res _ _ _ hy, gm_res _ _ _ hy]
  exact (hb' y i q hy.1 hq).trans ((hw' y i j q q hy.1 hy.2 hq hq).trans (congrArg (_ * ·) (hb' y j q hy.2 hq).symm))
end PositivityTheory.HtPt.Ce
