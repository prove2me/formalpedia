-- Prove2me | solution 1 for PositivityTheory.Xgn.HolomorphicChart.ptHom_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T09:41:51.136442+00:00
-- url     : https://prove2.me/submissions/219742da-aaa5-412b-b3da-8fb4634a785a

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_8e.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AnChart
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_c6.hex_54.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsHolomorphicChartAtPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.HolomorphicChart
namespace PositivityTheory.Xgn.HolomorphicChart
theorem _root_.solution {X : Scheme.{0}} (y : Sp ℂ ⟶ X) {V : X.Opens} (hV : IsAffineOpen V) (h : ⊤ ≤ y ⁻¹ᵁ V) :
    spMap (ptHom y V h) ≫ hV.fromSpec = y := by
  have := IsAffineOpen.SpecMap_appLE_fromSpec y hV (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at this
  show Spec.map (y.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) ≫ hV.fromSpec = y
  rw [Spec.map_comp, Category.assoc, this, ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
end PositivityTheory.Xgn.HolomorphicChart
