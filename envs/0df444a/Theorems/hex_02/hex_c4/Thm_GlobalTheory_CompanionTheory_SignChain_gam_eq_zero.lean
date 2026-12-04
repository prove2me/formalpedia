-- Prove2me | Theorems.hex_02.hex_c4.Thm_GlobalTheory_CompanionTheory_SignChain_gam_eq_zero
-- name    : GlobalTheory.CompanionTheory.SignChain.gam_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:19:49.53516+00:00
-- url     : https://prove2.me/theorems/02c41043-a84c-5f72-b96b-3992bdce0e6a
-- title:
--   Sign Chain: gam eq zero
-- statement:
--   The Sign Chain construction uses the gam eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightSupportBound.lean#L225-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SignConeWeightSupportBound.lean#L225-L342

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_fb.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SignConeWeightSupportBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SignChain
variable {m : ℕ}

theorem GlobalTheory.CompanionTheory.SignChain.gam_eq_zero (y : (Fin m → SignType) → ℝ) (M : ℝ) (a : Fin m → ℝ) (hy : ∀ e, |y e| ≤ M)
    (i : Fin m) (hi' : 2 * M < |a i|) : gam y a = 0 := by sorry
