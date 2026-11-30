-- Prove2me | Theorems.hex_25.hex_95.Thm_GlobalTheory_CompanionTheory_KapChain_rho_smul
-- name    : GlobalTheory.CompanionTheory.KapChain.rho_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:12.799318+00:00
-- url     : https://prove2.me/theorems/25958dff-4641-5715-a386-62a690ffaa13
-- title:
--   Kap Chain: rho smul
-- statement:
--   The Kap Chain construction uses the rho smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealizationSmul.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealizationSmul.lean#L8-L22

import Mathlib
import Definitions.hex_15.hex_35.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_OneSTr
import Definitions.hex_67.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealizationSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.Pb.Kap
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KapChain

theorem GlobalTheory.CompanionTheory.KapChain.rho_smul : ∀ {Λ A B K : Type} [CommRing Λ] [CommRing A] [CommRing B] [Field K] (C : Chain.{1} Λ A B K) {j : ℕ}
    (c : Λ) (x : ∀ n, C.S n j) (f : Module.Dual K (C.V j) →+ B), C.Rho x f →
    C.Rho (c • x) ((AddMonoidHom.mulLeft (C.ι (C.lam c))).comp f) := by sorry
