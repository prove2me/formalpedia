-- Prove2me | Theorems.hex_0c.hex_d0.Thm_GlobalTheory_CompanionTheory_Ar_Num_SubQuotCk_exists_pull
-- name    : GlobalTheory.CompanionTheory.Ar.Num.SubQuotCk.exists_pull
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T04:12:13.62116+00:00
-- url     : https://prove2.me/theorems/0cd08b89-0e50-5e71-899f-4321974c9c3c
-- title:
--   Sub Quot Ck: exists pull
-- statement:
--   The Sub Quot Ck construction uses the exists pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DvrBundleStatementB.lean#L161-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DvrBundleStatementB.lean#L161-L165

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

theorem GlobalTheory.CompanionTheory.Ar.Num.SubQuotCk.exists_pull {M : ℕ} {W : Type} [AddCommGroup W] [Module Ω W] {x : (Σ k, ι k) → Ω}
    (B : ChartBundle O (mseg x) M W) {K' : Type} [Fintype K'] [DecidableEq K'] {ι' : K' → Type}
    [∀ k, Fintype (ι' k)] (z : (Σ k, ι' k) → Ω) :
    ∃ BB : ChartBundle O (mseg (joinCoord x z)) M W, IsPull O x z B BB := by sorry
