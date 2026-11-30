-- Prove2me | Theorems.hex_45.hex_e9.Thm_GlobalTheory_CompanionTheory_SwapRoot_blockM_out
-- name    : GlobalTheory.CompanionTheory.SwapRoot.blockM_out
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:16:07.971057+00:00
-- url     : https://prove2.me/theorems/45e99a2f-0270-5efa-ad20-eea023eebd8e
-- title:
--   Swap Root: block M out
-- statement:
--   The Swap Root construction uses the block M out property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeAntidiagFixed.lean#L338-L343
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConjTransposeAntidiagFixed.lean#L338-L343

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot
variable {L : Type} [Field L] {n : ℕ}

theorem GlobalTheory.CompanionTheory.SwapRoot.blockM_out (a : ℕ) (h : 2 * (a + 2) ≤ n) (X Y : Matrix (Fin 2) (Fin 2) L) {b d : Fin n}
    (h1 : (∀ p, b ≠ cI n a h p) ∨ ∀ p, d ≠ cI n a h p) (h2 : (∀ p, b ≠ cJ n a h p) ∨ ∀ p, d ≠ cJ n a h p) :
    blockM a h X Y b d = (1 : Matrix (Fin n) (Fin n) L) b d := by sorry
