-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GagaRat.reg_transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:05:26.472199+00:00
-- url     : https://prove2.me/submissions/8eae3c2f-f34a-42a2-9034-1df8c5fa2d8a

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_75.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorComplexStatement
import Definitions.hex_52.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperModelGenericFibreCompareStatement
import Definitions.hex_f9.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeBasisPullbackDominantStatement
import Definitions.hex_1c.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GermStalkClosedPointToBaseChange
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AlgClosedTensorIsDomainStatement
import Definitions.hex_db.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorEmbedding
import Theorems.hex_19.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_genMap_open
import Theorems.hex_dc.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_stalkMap_bijective
import Theorems.hex_9e.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_CptModel_mem_regAt_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
variable {Y : Scheme.{0}} {R F : Type} [CommRing R] [Field F]
namespace GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
theorem _root_.solution (ζ : Sp F ⟶ Y) (j : Sp R ⟶ Y) [IsOpenImmersion j] (e : R →+* F)
    (hζ : spMap e ≫ j = ζ) (P : Sp R) (h : genPt ζ ⤳ j P) (c : F) :
    c ∈ regAt ζ ⟨j P, h⟩ ↔ ∃ a s : R, s ∉ P.asIdeal ∧ e s ≠ 0 ∧ c * e s = e a := by
  subst hζ
  have h₀ : genPt (CptModel.pt e) ⤳ P := j.isOpenEmbedding.isInducing.specializes_iff.1 h
  rw [← CptModel.mem_regAt_iff e ⟨P, h₀⟩ c]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, (genMap_open e j ⟨P, h₀⟩ h x).symm⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := (stalkMap_bijective j P).2 x
    exact ⟨x, genMap_open e j ⟨P, h₀⟩ h x⟩
end GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
