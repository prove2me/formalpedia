-- Prove2me | Theorems.hex_20.hex_fc.Thm_GlobalTheory_CompanionTheory_CechSerre_lower_fin
-- name    : GlobalTheory.CompanionTheory.CechSerre.lower_fin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:07:11.935201+00:00
-- url     : https://prove2.me/theorems/20fc6c44-1685-5896-9223-2ea75b305160
-- title:
--   Cech Serre: lower fin
-- statement:
--   The Cech Serre construction uses the lower fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreClassOfCechSpectralSequence.lean#L346-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SerreClassOfCechSpectralSequence.lean#L346-L357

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

theorem GlobalTheory.CompanionTheory.CechSerre.lower_fin (x : ∀ p q, K.X p q) (hT : x ∈ K.T n) {a q : ℕ} (haq : a + q = n) (h0 : ∀ p q, p < a → x p q = 0)
    (W : ∀ p q, K.X p q) (hW : ∀ p r, p < a + 1 → K.D W p r = K.sgl a q (x a q) p r) :
    ∀ p r, p < a + 1 → (x - K.D W) p r = 0 := by sorry
