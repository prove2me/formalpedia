-- Prove2me | Theorems.hex_46.hex_28.Thm_GlobalTheory_CompanionTheory_SqrtCount_exists_root
-- name    : GlobalTheory.CompanionTheory.SqrtCount.exists_root
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:59.873159+00:00
-- url     : https://prove2.me/theorems/46287764-46a0-5255-927f-dc5532098a04
-- title:
--   Sqrt Count: exists root
-- statement:
--   The Sqrt Count construction uses the exists root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L222-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L222-L241

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_fe.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountOfNotDvdJacobi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SqrtCount

theorem GlobalTheory.CompanionTheory.SqrtCount.exists_root {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) {n : ℤ} (hn : ¬ (p : ℤ) ∣ n) {b₀ : ℤ}
    (h₀ : (p : ℤ) ∣ b₀ ^ 2 - n) : ∀ j : ℕ, ∃ b : ℤ, (p : ℤ) ^ (j + 1) ∣ b ^ 2 - n := by sorry
