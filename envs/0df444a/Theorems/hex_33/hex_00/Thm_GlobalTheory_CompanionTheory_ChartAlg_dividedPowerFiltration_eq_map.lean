-- Prove2me | Theorems.hex_33.hex_00.Thm_GlobalTheory_CompanionTheory_ChartAlg_dividedPowerFiltration_eq_map
-- name    : GlobalTheory.CompanionTheory.ChartAlg.dividedPowerFiltration_eq_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:34:54.279252+00:00
-- url     : https://prove2.me/theorems/3300a900-4cf3-5cdc-8db4-d3fde8ad959f
-- title:
--   Chart Alg: divided Power Filtration eq map
-- statement:
--   The Chart Alg construction uses the divided Power Filtration eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L200-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsChartFromCoordinates.lean#L200-L220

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
variable {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J)
variable {R : Type} [CommRing R] {I : Ideal R} (γ : DividedPowers I)

theorem GlobalTheory.CompanionTheory.ChartAlg.dividedPowerFiltration_eq_map (f : R →+* B) (δ : DividedPowers (I.map f)) (h : IsDPMorphism γ δ f) (r : ℕ) :
    pdP δ r = (pdP γ r).map f := by sorry
