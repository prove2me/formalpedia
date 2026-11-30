-- Prove2me | Theorems.hex_0b.hex_ba.Thm_GlobalTheory_T_chart_bundle_finitely_generated
-- name    : GlobalTheory.T.chart_bundle_finitely_generated
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:11:31.566134+00:00
-- url     : https://prove2.me/theorems/0bba2bcb-85d6-59ce-8bce-148cdfd4d585
-- title:
--   T: chart bundle finitely generated
-- statement:
--   The T construction uses the chart bundle finitely generated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ChartBundleFinitelyGeneratedStatement.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ChartBundleFinitelyGeneratedStatement.lean#L10-L13

import Mathlib
import Definitions.hex_27.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartBundleFinitelyGenerated
import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_4d.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_BundleObjects
import Definitions.hex_57.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartBundleFinitelyGeneratedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GlobalTheory.CompanionTheory.Ar.Num (dotDual)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.chart_bundle_finitely_generated : ∀ (O : Type) [CommRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (ι : Type) (x : ι → Ω) (r : ℕ)
    (B : ChartBundle O x r (Fin r → Ω)) (c : ι), x c ≠ 0 → ∃ (n : ℕ) (s : Fin n → Fin r → Ω), (∀ k, s k ∈ B.lat c) ∧
      ∀ e ∈ B.lat c, ∃ a : Fin n → Ω, (∀ k, a k ∈ chartRing O x c) ∧ e = ∑ k, a k • s k := by sorry
