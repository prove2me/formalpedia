-- Prove2me | Theorems.hex_3c.hex_38.Thm_GlobalTheory_CompanionTheory_HalfWeight_root_of_unity_character_add
-- name    : GlobalTheory.CompanionTheory.HalfWeight.root_of_unity_character_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:59:57.034624+00:00
-- url     : https://prove2.me/theorems/3c3859c9-972a-5067-86fd-5e3a638e67a0
-- title:
--   Half Weight: root of unity character add
-- statement:
--   The Half Weight construction uses the root of unity character add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootOfUnityCharacterPeriodic.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootOfUnityCharacterPeriodic.lean#L22-L26

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_90.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootOfUnityCharacterPeriodic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight
open Finset

theorem GlobalTheory.CompanionTheory.HalfWeight.root_of_unity_character_add (d : ℕ) (m k : ℤ) : e1 d (m + k) = e1 d m * e1 d k := by sorry
