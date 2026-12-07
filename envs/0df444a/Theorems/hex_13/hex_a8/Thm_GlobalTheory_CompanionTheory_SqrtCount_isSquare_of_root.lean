-- Prove2me | Theorems.hex_13.hex_a8.Thm_GlobalTheory_CompanionTheory_SqrtCount_isSquare_of_root
-- name    : GlobalTheory.CompanionTheory.SqrtCount.isSquare_of_root
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:49.590286+00:00
-- url     : https://prove2.me/theorems/13a89768-4b2b-5d3f-a80e-55cb4b04c3c9
-- title:
--   Sqrt Count: is Square of root
-- statement:
--   The Sqrt Count construction uses the is Square of root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L243-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountOfNotDvdJacobi.lean#L243-L248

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

theorem GlobalTheory.CompanionTheory.SqrtCount.isSquare_of_root {p : ℕ} {j : ℕ} {n : ℤ} (x : ZMod (p ^ (j + 1)))
    (hx : x ^ 2 = (n : ZMod (p ^ (j + 1)))) : IsSquare (n : ZMod p) := by sorry
