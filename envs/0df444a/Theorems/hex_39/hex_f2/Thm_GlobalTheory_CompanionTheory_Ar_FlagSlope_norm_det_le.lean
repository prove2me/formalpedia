-- Prove2me | Theorems.hex_39.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_FlagSlope_norm_det_le
-- name    : GlobalTheory.CompanionTheory.Ar.FlagSlope.norm_det_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T14:15:48.497135+00:00
-- url     : https://prove2.me/theorems/39f24a31-47e3-5baf-9d85-5d55570c78cc
-- title:
--   Flag Slope: norm det le
-- statement:
--   The Flag Slope construction uses the norm det le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/IntegralFlagEmbeddingCriterion.lean#L117-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/IntegralFlagEmbeddingCriterion.lean#L117-L204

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

theorem GlobalTheory.CompanionTheory.Ar.FlagSlope.norm_det_le {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) (a : Fin m → ℝ) (ha : ∀ i, 0 < a i)
    (h : ∀ (i : Fin m) (c : Fin m → ℂ), (∀ k < i, ∑ j, c j * C k j = 0) →
      ‖∑ j, c j * C i j‖ ≤ a i * √(∑ j, ‖c j‖ ^ 2)) :
    ‖C.det‖ ≤ ∏ i, a i := by sorry
