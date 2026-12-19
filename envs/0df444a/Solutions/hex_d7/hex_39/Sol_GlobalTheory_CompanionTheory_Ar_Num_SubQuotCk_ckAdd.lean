-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.SubQuotCk.ckAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T04:59:55.471729+00:00
-- url     : https://prove2.me/submissions/1e52f488-c068-446e-9311-e37f6303e2dc

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_56.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Inhabit
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_3d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBaseExtensionStatement
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBundleChainStatement
import Definitions.hex_c3.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagComparisonStatement
import Definitions.hex_5c.hex_72.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleBaseExtensionStatement
import Definitions.hex_ea.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleBaseExtensionUniqueStatement
import Definitions.hex_4e.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleShortExactStatement
import Definitions.hex_71.hex_52.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagPairBaseExtensionStatement
import Definitions.hex_2f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChernClassOnFlagPairStatement
import Definitions.hex_f3.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubQuotientStatementStatement
import Definitions.hex_65.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrBundleStatementB
import Theorems.hex_7e.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_Num_SubQuotCk_exists_flag
import Theorems.hex_0c.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Num_SubQuotCk_exists_pull
import Theorems.hex_67.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_Num_SubQuotCk_descend
import Theorems.hex_36.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_Num_SubQuotCk_ckAdd_of_one
import Theorems.hex_17.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RelSectionsLarge_descend_7833d233f84f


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.SubQuotCk
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Ω : Type} [Field Ω]
  [Algebra O Ω] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {N N₁ N₂ : ℕ} {V V₁ V₂ : Type} [AddCommGroup V] [Module Ω V]
  [AddCommGroup V₁] [Module Ω V₁] [AddCommGroup V₂] [Module Ω V₂]
namespace GlobalTheory.CompanionTheory.Ar.Num.SubQuotCk
theorem _root_.solution {ϖ : O} (hϖ : Irreducible ϖ) {x : (Σ k, ι k) → Ω} {d : ℕ}
    {E E' : ChartBundle O (mseg x) N V} {i : V₁ →ₗ[Ω] V} {p : V →ₗ[Ω] V₂}
    {E₁ E₁' : ChartBundle O (mseg x) N₁ V₁} {E₂ E₂' : ChartBundle O (mseg x) N₂ V₂}
    (hS : Setup x d E E' i p E₁ E₁' E₂ E₂') : CkAdd x d E E' E₁ E₁' E₂ E₂' := by
  obtain ⟨K', _, _, ι', _, z, B, B', hz, hbir, q0, q0', hc⟩ := exists_flag hϖ hS.1 hS.2.1
  obtain ⟨E₁B, p1⟩ := exists_pull E₁ z
  obtain ⟨E₁'B, p1'⟩ := exists_pull E₁' z
  obtain ⟨E₂B, p2⟩ := exists_pull E₂ z
  obtain ⟨E₂'B, p2'⟩ := exists_pull E₂' z
  exact descend hS hz hbir q0 q0' p1 p1' p2 p2' fun hS' => ckAdd_of_one hϖ hS' hc
end GlobalTheory.CompanionTheory.Ar.Num.SubQuotCk
