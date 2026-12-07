-- Prove2me | Theorems.hex_0a.hex_5a.Thm_GlobalTheory_CompanionTheory_SqrtCount_key
-- name    : GlobalTheory.CompanionTheory.SqrtCount.key
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:56.445518+00:00
-- url     : https://prove2.me/theorems/0a5a7285-12a6-5ccd-8dab-57b64605b283
-- title:
--   Sqrt Count: key
-- statement:
--   The Sqrt Count construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L68-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L68-L90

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

theorem GlobalTheory.CompanionTheory.SqrtCount.key {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (a b : ℤ) (j h : ℕ)
    (hb : ¬ (p : ℤ) ^ (h + 1) ∣ b) (hd : (p : ℤ) ^ j ∣ a ^ 2 - b ^ 2) :
    (p : ℤ) ^ (j - h) ∣ a - b ∨ (p : ℤ) ^ (j - h) ∣ a + b := by sorry
