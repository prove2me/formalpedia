-- Prove2me | Theorems.hex_22.hex_9d.Thm_GlobalTheory_CompanionTheory_SqrtCount_rootCount_le_factorization
-- name    : GlobalTheory.CompanionTheory.SqrtCount.rootCount_le_factorization
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:13.231829+00:00
-- url     : https://prove2.me/theorems/229ddccf-49cb-51b1-85e6-244aa41ff255
-- title:
--   Sqrt Count: root Count le factorization
-- statement:
--   The Sqrt Count construction uses the root Count le factorization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L176-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L176-L183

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

theorem GlobalTheory.CompanionTheory.SqrtCount.rootCount_le_factorization {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) {n : ℤ} (hn : n ≠ 0)
    (j : ℕ) : rootCount n (p ^ j) ≤ 2 * p ^ n.natAbs.factorization p := by sorry
