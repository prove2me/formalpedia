-- Prove2me | Theorems.hex_31.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Num_LineCk_chartHom_coe
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LineCk.chartHom_coe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T04:19:18.957731+00:00
-- url     : https://prove2.me/theorems/31849404-3120-569c-b714-ce13b0fa8483
-- title:
--   Line Ck: chart Hom coe
-- statement:
--   The Line Ck construction uses the chart Hom coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LineBundleModelDegree.lean#L116-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LineBundleModelDegree.lean#L116-L121

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_2f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChernClassOnFlagPairStatement
import Definitions.hex_24.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineBundleModelDegree
import Theorems.hex_75.hex_40.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityEmbedding_holds_chartHom_coe_900b030d0f63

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LineCk
variable {O : Type*} [CommRing O] {Ω : Type*} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Num.LineCk.chartHom_coe (x : (Σ k, ι k) → Ω) {s : ∀ k, ι k} (hs : mseg x s ≠ 0) (h : MRing ι O) :
    ((chartHom (O := O) x hs h : chartRing O (mseg x) s) : Ω) =
      aeval (fun p : Σ k, ι k => x p / x ⟨p.1, s p.1⟩) h := by sorry
