-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CkPullBirat.closure_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T04:08:30.922157+00:00
-- url     : https://prove2.me/submissions/41b7086a-4ccc-4f6a-9e44-ba6894f7d64f

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_f5.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberRelabel
import Definitions.hex_3f.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinJoinPull
import Definitions.hex_c3.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagComparisonStatement
import Definitions.hex_09.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBundleChain
import Definitions.hex_5e.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagDifferenceStatement
import Definitions.hex_8b.hex_f2.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullPreserve
import Definitions.hex_f8.hex_5c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XRelabelBundle
import Definitions.hex_00.hex_15.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBaseExtension
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_48.hex_f4.Thm_PositivityTheory_Xgn_A_pull_preserve_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CkPullBirat
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (restrictChart)
namespace GlobalTheory.CompanionTheory.Ar.CkPullBirat
theorem _root_.solution {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω] {V : Type}
    [AddCommGroup V] [Module Ω V] (R R' : Subalgebra O Ω) (h : R ≤ R') (L : AddSubgroup V) :
    AddSubgroup.closure {v | ∃ a ∈ R', ∃ e ∈ AddSubgroup.closure {v | ∃ a ∈ R, ∃ e ∈ L, v = a • e},
      v = a • e} = AddSubgroup.closure {v | ∃ a ∈ R', ∃ e ∈ L, v = a • e} := by
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    rintro v ⟨a, ha, e, he, rfl⟩
    refine PositivityTheory.Xgn.A_pull_preserve.smul_mem R' L a ha e (AddSubgroup.closure_mono ?_ he)
    rintro v ⟨b, hb, e, he, rfl⟩
    exact ⟨b, h hb, e, he, rfl⟩
  · apply AddSubgroup.closure_mono
    rintro v ⟨a, ha, e, he, rfl⟩
    exact ⟨a, ha, e, AddSubgroup.subset_closure ⟨1, one_mem _, e, he, (one_smul _ _).symm⟩, rfl⟩
end GlobalTheory.CompanionTheory.Ar.CkPullBirat
