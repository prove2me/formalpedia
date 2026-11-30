-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GagaRat.chart_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:47:47.666972+00:00
-- url     : https://prove2.me/submissions/2f9c689d-fb0f-4f02-90ad-374e51644316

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
import Theorems.hex_04.hex_11.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_exists_chart
import Theorems.hex_e9.hex_4c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_spMap_comp
import Theorems.hex_f1.hex_55.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaRat_exists_ringHom_of_mem
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_99.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GagaC_ChartAt_exists_chart
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open TensorProduct
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
variable {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
theorem _root_.solution {K C : Type} [Field K] [Field C] [Algebra K C] [Algebra K Ω] [IsDomain (Ω ⊗[K] C)]
    (s : X ⟶ Sp K) (ξ : Sp Ω ⟶ X) (hξs : ξ ≫ s = spMap (algebraMap K Ω))
    (ξ' : Sp (FractionRing (Ω ⊗[K] C)) ⟶ pullback s (spMap (algebraMap K C)))
    (h1 : ξ' ≫ pullback.fst s (spMap (algebraMap K C)) =
      spMap ((algebraMap (Ω ⊗[K] C) (FractionRing (Ω ⊗[K] C))).comp
        (Algebra.TensorProduct.includeLeftRingHom (R := K) (A := Ω) (B := C))) ≫ ξ)
    (h2 : ξ' ≫ pullback.snd s (spMap (algebraMap K C)) =
      spMap ((algebraMap (Ω ⊗[K] C) (FractionRing (Ω ⊗[K] C))).comp
        (Algebra.TensorProduct.includeRight (R := K) (A := Ω) (B := C)).toRingHom))
    (U : X.Opens) (hU : IsAffineOpen U) (hmem : genPt ξ ∈ U) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A) (a : Sp A ⟶ X)
      (j : Sp (A ⊗[K] C) ⟶ pullback s (spMap (algebraMap K C))) (φ : A →ₐ[K] Ω),
      IsOpenImmersion a ∧ Set.range a = (U : Set X) ∧ spMap φ.toRingHom ≫ a = ξ ∧ IsOpenImmersion j ∧
      j ≫ pullback.fst s (spMap (algebraMap K C)) =
        spMap (Algebra.TensorProduct.includeLeftRingHom (R := K) (A := A) (B := C)) ≫ a ∧
      Set.range j = pullback.fst s (spMap (algebraMap K C)) ⁻¹' (U : Set X) ∧
      spMap ((algebraMap (Ω ⊗[K] C) (FractionRing (Ω ⊗[K] C))).comp
        (Algebra.TensorProduct.map φ (AlgHom.id K C)).toRingHom) ≫ j = ξ' := by
  obtain ⟨A, _, _, a, j, ha, hr, has, hj, hjf, hjs, hjr⟩ := exists_chart (C := C) s U hU
  obtain ⟨φ₀, hφ₀⟩ := exists_ringHom_of_mem a ξ (by rw [hr]; exact hmem)
  have hcomm : ∀ k, φ₀ (algebraMap K A k) = algebraMap K Ω k := by
    have e : spMap (φ₀.comp (algebraMap K A)) = spMap (algebraMap K Ω) := by
      rw [← hξs, ← hφ₀, Category.assoc, has, spMap_comp]
    have e2 := Spec.map_injective e
    exact fun k => congrArg (fun t => t.hom k) e2
  let φ : A →ₐ[K] Ω := { φ₀ with commutes' := hcomm }
  refine ⟨A, _, _, a, j, φ, ha, hr, hφ₀, hj, hjf, hjr, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, hjf, h1, ← Category.assoc, spMap_comp, ← hφ₀, ← Category.assoc, spMap_comp]
    congr 2
  · rw [Category.assoc, hjs, h2, spMap_comp]
    have e : ((algebraMap (Ω ⊗[K] C) (FractionRing (Ω ⊗[K] C))).comp
        (Algebra.TensorProduct.map φ (AlgHom.id K C)).toRingHom).comp
          (Algebra.TensorProduct.includeRight (R := K) (A := A) (B := C)).toRingHom =
        (algebraMap (Ω ⊗[K] C) (FractionRing (Ω ⊗[K] C))).comp
          (Algebra.TensorProduct.includeRight (R := K) (A := Ω) (B := C)).toRingHom := by
      ext x
      simp
    rw [e]
end GlobalTheory.CompanionTheory.Ar.Flat.GagaRat
