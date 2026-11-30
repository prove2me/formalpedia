-- Prove2me | solution 1 for PositivityTheory.Xgn.GeometricOfPeriods.exists_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:31:06.279465+00:00
-- url     : https://prove2.me/submissions/594fe310-1f1f-4a84-b954-3f169a201c7e

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_5b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsContraction
import Definitions.hex_28.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SameCompOfIsHolTo
import Definitions.hex_7a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LiftIdempotentEqOfSameComplexComponent
import Definitions.hex_c1.hex_4d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_LocallyQuasiFiniteSpMap
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GeometricOfPeriods
open Polynomial
namespace PositivityTheory.Xgn.GeometricOfPeriods
theorem _root_.solution {F R : Type} [Field F] [Algebra F ℂ] [CommRing R] [IsDomain R] [Algebra F R]
    [Algebra.FiniteType F R] (f : R) (hf : IsIntegral F f) (r : ℂ) (hr : aeval r (minpoly F f) = 0) :
    ∃ p : R →ₐ[F] ℂ, p f = r := by
  haveI : Fact (Irreducible (minpoly F f)) := ⟨minpoly.irreducible hf⟩
  let L := AdjoinRoot (minpoly F f)
  let a : L →ₐ[F] R := AdjoinRoot.liftAlgHom (minpoly F f) (Algebra.ofId F R) f (minpoly.aeval F f)
  let b : L →ₐ[F] ℂ := AdjoinRoot.liftAlgHom (minpoly F f) (Algebra.ofId F ℂ) r hr
  have ha : a (AdjoinRoot.root _) = f := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hb : b (AdjoinRoot.root _) = r := AdjoinRoot.liftAlgHom_root _ _ _ _
  letI : Algebra L R := a.toRingHom.toAlgebra
  letI : Algebra L ℂ := b.toRingHom.toAlgebra
  haveI : IsScalarTower F L R := IsScalarTower.of_algebraMap_eq fun x => (a.commutes x).symm
  haveI : IsScalarTower F L ℂ := IsScalarTower.of_algebraMap_eq fun x => (b.commutes x).symm
  haveI : Algebra.FiniteType L R := Algebra.FiniteType.of_restrictScalars_finiteType F L R
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  letI : Field (R ⧸ M) := Ideal.Quotient.field M
  haveI : Module.Finite L (R ⧸ M) := finite_of_finite_type_of_isJacobsonRing L (R ⧸ M)
  let q : (R ⧸ M) →ₐ[L] ℂ := IsAlgClosed.lift
  let p : R →ₐ[L] ℂ := q.comp (Ideal.Quotient.mkₐ L M)
  refine ⟨p.restrictScalars F, ?_⟩
  have := p.commutes (AdjoinRoot.root (minpoly F f))
  change p (a _) = b _ at this
  rw [ha, hb] at this
  exact this
end PositivityTheory.Xgn.GeometricOfPeriods
