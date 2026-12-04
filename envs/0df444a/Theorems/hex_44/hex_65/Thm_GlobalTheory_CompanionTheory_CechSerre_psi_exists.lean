-- Prove2me | Theorems.hex_44.hex_65.Thm_GlobalTheory_CompanionTheory_CechSerre_psi_exists
-- name    : GlobalTheory.CompanionTheory.CechSerre.psi_exists
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:07:12.234137+00:00
-- url     : https://prove2.me/theorems/44655b19-a0e4-5b7e-9779-8fdf0cbdbb7e
-- title:
--   Cech Serre: psi exists
-- statement:
--   The Cech Serre construction uses the psi exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreClassOfCechSpectralSequence.lean#L380-L408
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreClassOfCechSpectralSequence.lean#L380-L408

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
variable {R : Type} [CommRing R] (K : DCx.{w} R) {n : ℕ}

theorem GlobalTheory.CompanionTheory.CechSerre.psi_exists : ∀ {R : Type} [CommRing R] (K : DCx.{w} R) (n a q : ℕ), a + q = n → ∃ ψ : Zf K n a →ₗ[R] (colH K q).H a, ∀ z, ψ z = 0 → clsZ K n a z ∈ Ff K n (a + 1) := by sorry
