-- Prove2me | Theorems.hex_47.hex_b6.Thm_GlobalTheory_CompanionTheory_SquareRootCount_geom_addChar
-- name    : GlobalTheory.CompanionTheory.SquareRootCount.geom_addChar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:00:06.25183+00:00
-- url     : https://prove2.me/theorems/47b6ef16-aeac-51de-9a13-b5293cc46c7c
-- title:
--   Square Root Count: geom add Char
-- statement:
--   The Square Root Count construction uses the geom add Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountEqCardZmod.lean#L18-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountEqCardZmod.lean#L18-L39

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_7a.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountEqCardZmod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SquareRootCount

theorem GlobalTheory.CompanionTheory.SquareRootCount.geom_addChar {e : ℕ} (he : 0 < e) (m : ℤ) :
    ∑ r ∈ range e, addCharAt e ((r : ℤ) * m) = if (e : ℤ) ∣ m then (e : ℂ) else 0 := by sorry
