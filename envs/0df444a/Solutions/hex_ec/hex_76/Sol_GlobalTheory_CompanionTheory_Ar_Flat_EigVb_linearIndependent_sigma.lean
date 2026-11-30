-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.EigVb.linearIndependent_sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:48:13.660414+00:00
-- url     : https://prove2.me/submissions/f68f8dd9-60a1-4ee9-a682-3e82a1be25d3

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_54.hex_ac.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfB
import Definitions.hex_14.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundle
import Theorems.hex_8d.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_HT_ProjEig_eigProj_spec
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.EigVb
namespace GlobalTheory.CompanionTheory.Ar.Flat.EigVb
theorem _root_.solution {Ω V F : Type} [Field Ω] [CharZero Ω] [AddCommGroup V] [Module Ω V] [Field F]
    [NumberField F] (ρ : 𝓞 F →+* Module.End Ω V) {I : Type} [Fintype I] (φ : I → (F →+* Ω))
    (hφ : Function.Injective φ) {r : I → ℕ} (b : ∀ s, Fin (r s) → V) (hb : ∀ s, LinearIndependent Ω (b s))
    (hm : ∀ s i, b s i ∈ HT.eigSp ρ (φ s)) :
    LinearIndependent Ω (fun i : Σ s, Fin (r s) => b i.1 i.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  rintro g hg ⟨s, j⟩
  have spec := HT.ProjEig.eigProj_spec Ω V F ρ (φ s)
  have h1 := congrArg (HT.eigProj ρ (φ s)) hg
  rw [map_sum, map_zero, Fintype.sum_sigma] at h1
  have h2 : ∑ j, HT.eigProj ρ (φ s) (g ⟨s, j⟩ • b s j) = 0 := by
    rw [← h1]
    symm
    refine Finset.sum_eq_single s (fun t _ ht => Finset.sum_eq_zero fun j _ => ?_) (by simp)
    rw [map_smul, spec.2.2.1 (φ t) (hφ.ne ht) _ (hm t j), smul_zero]
  simp_rw [map_smul, spec.2.1 _ (hm s _)] at h2
  exact Fintype.linearIndependent_iff.1 (hb s) _ h2 j
end GlobalTheory.CompanionTheory.Ar.Flat.EigVb
