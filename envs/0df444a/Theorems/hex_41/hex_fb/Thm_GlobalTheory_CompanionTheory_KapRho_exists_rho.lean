-- Prove2me | Theorems.hex_41.hex_fb.Thm_GlobalTheory_CompanionTheory_KapRho_exists_rho
-- name    : GlobalTheory.CompanionTheory.KapRho.exists_rho
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:10.964744+00:00
-- url     : https://prove2.me/theorems/41fb217f-8c90-58d3-bd0c-328b8b52c72b
-- title:
--   Kap Rho: exists rho
-- statement:
--   The Kap Rho construction uses the exists rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRealizationOfCompatible.lean#L8-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsRealizationOfCompatible.lean#L8-L37

import Mathlib
import Definitions.hex_15.hex_35.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_OneSTr
import Definitions.hex_22.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRealizationOfCompatible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Pb.Kap
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KapRho

theorem GlobalTheory.CompanionTheory.KapRho.exists_rho {Λ A B K : Type} [CommRing Λ] [CommRing A] [CommRing B] [Field K]
    (C : Chain.{1} Λ A B K) (hC : C.Good) {j : ℕ} (x : ∀ n, C.S n j) (hx : C.Comp x) :
    ∃ f : Module.Dual K (C.V j) →+ B, C.Rho x f := by sorry
