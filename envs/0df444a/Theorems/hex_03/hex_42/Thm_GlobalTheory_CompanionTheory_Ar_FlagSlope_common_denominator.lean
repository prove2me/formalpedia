-- Prove2me | Theorems.hex_03.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_FlagSlope_common_denominator
-- name    : GlobalTheory.CompanionTheory.Ar.FlagSlope.common_denominator
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:15:44.160081+00:00
-- url     : https://prove2.me/theorems/0342d3e1-faa0-5f2f-943f-863b47cd4cbc
-- title:
--   Flag Slope: common denominator
-- statement:
--   The Flag Slope construction uses the common denominator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/IntegralFlagEmbeddingCriterion.lean#L206-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/IntegralFlagEmbeddingCriterion.lean#L206-L227

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_3f.hex_2e.Def_GroundTheory_PAdicHodge_SlopeCauchyBinet
import Definitions.hex_e9.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IntegralFlagEmbeddingCriterion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagSlope
open Matrix InnerProductSpace

theorem GlobalTheory.CompanionTheory.Ar.FlagSlope.common_denominator {K : Type*} [Field K] [NumberField K]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) {m : ℕ} (c : Fin m → K)
    (hc : ∀ j, v.valuation K (c j) ≤ 1) :
    ∃ s : 𝓞 K, v.valuation K (s : K) = 1 ∧ ∃ y : Fin m → 𝓞 K, ∀ j, (y j : K) = (s : K) * c j := by sorry
