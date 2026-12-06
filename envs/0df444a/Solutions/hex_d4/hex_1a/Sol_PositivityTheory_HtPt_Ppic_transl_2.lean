-- Prove2me | solution 2 for PositivityTheory.HtPt.Ppic.transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:19:09.517877+00:00
-- url     : https://prove2.me/submissions/d36ecd58-e140-4bc3-b641-88e619aa6f4b

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_55.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsAbLift
import Definitions.hex_f3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsIsoOfFlatOfClosedPoint
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_a2.hex_bd.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PpicTransl
import Theorems.hex_71.hex_81.Thm_PositivityTheory_HtPt_Ppic_isIso_transl
import Theorems.hex_0e.hex_73.Thm_PositivityTheory_HtPt_Ppic_kTriv_transl
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_19.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_isLB
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_b3.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_relAmple_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ppic
open GlobalTheory.CechPic GlobalTheory.PrimitiveOverValuationRing
namespace PositivityTheory.HtPt.Ppic
theorem _root_.solution : ∀ (Q : Out.PolAV (Sp ℂ)) (M : LB Q.A.left), M.IsLB → ∀ x : 𝟙_ (Over (Sp ℂ)) ⟶ Q.A, LBIso M (Q.L.pull ((toUnit Q.A ≫ x) * 𝟙 Q.A).left) → Out.RelAmple Q.A M ∧ Out.KTriv Q.A M := by
  intro Q M hM x h
  have := Q.isAb.comm
  refine ⟨?_, kTriv_transl Q.isLB hM x h Q.ktriv⟩
  obtain ⟨w, hw⟩ := h
  have := isIso_transl x
  have : IsIso ((toUnit Q.A ≫ x) * 𝟙 Q.A).left :=
    inferInstanceAs (IsIso ((Over.forget (Sp ℂ)).map ((toUnit Q.A ≫ x) * 𝟙 Q.A)))
  have sq : IsPullback ((toUnit Q.A ≫ x) * 𝟙 Q.A).left Q.A.hom Q.A.hom (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
  exact relAmple_pull sq Q.isLB hM ((isGen_iff w).1 hw) ⊤ (isAffineOpen_top _) (fun _ => trivial) Q.ample
end PositivityTheory.HtPt.Ppic
