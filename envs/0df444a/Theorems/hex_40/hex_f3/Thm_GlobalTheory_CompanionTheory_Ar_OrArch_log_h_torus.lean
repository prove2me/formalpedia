-- Prove2me | Theorems.hex_40.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_OrArch_log_h_torus
-- name    : GlobalTheory.CompanionTheory.Ar.OrArch.log_h_torus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:26:19.601173+00:00
-- url     : https://prove2.me/theorems/40f35e0a-5445-58d3-9b99-300b64f9fb56
-- title:
--   Or Arch: log h torus
-- statement:
--   The Or Arch construction uses the log h torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginPointCompare.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginPointCompare.lean#L21-L27

import Mathlib
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_1f.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinModelPointsProjectStatement
import Definitions.hex_f0.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootModelFlagCompareStatement
import Definitions.hex_a2.hex_02.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplierLine
import Definitions.hex_85.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginPointCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrArch
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.OrArch.log_h_torus (A : HermLine ι) {c : K → ℂ} (hc : ∀ k, c k ≠ 0) {w : (Σ k, ι k) → ℂ}
    (hw : ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0) :
    Real.log (A.h fun p => c p.1 * w p) = ∑ k, (A.a k : ℝ) * Real.log ‖c k‖ + Real.log (A.h w) := by sorry
