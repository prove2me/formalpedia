-- Prove2me | Theorems.hex_06.hex_06.Thm_GlobalTheory_CompanionTheory_ChartAlg_exists_dp
-- name    : GlobalTheory.CompanionTheory.ChartAlg.exists_dp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:34:57.063158+00:00
-- url     : https://prove2.me/theorems/0606abb8-dd30-5c41-98c5-0ac580692413
-- title:
--   Chart Alg: exists dp
-- statement:
--   The Chart Alg construction uses the exists dp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L129-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L129-L135

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartAlg
variable {B : Type} [CommRing B]
variable (J : Ideal B) (h : ∀ x ∈ J, HasDP J x)
variable {J h}

theorem GlobalTheory.CompanionTheory.ChartAlg.exists_dp {R : Type} [CommRing R] {I : Ideal R} (γ : DividedPowers I) (f : R →+* B)
    (hn : ∀ n : ℕ, n ≠ 0 → ∀ x : B, (n : B) * x = 0 → x = 0) :
    ∃ δ : DividedPowers (I.map f), IsDPMorphism γ δ f := by sorry
