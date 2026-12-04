-- Prove2me | Theorems.hex_3a.hex_91.Thm_GlobalTheory_CompanionTheory_LinRec_aeval_diff
-- name    : GlobalTheory.CompanionTheory.LinRec.aeval_diff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:21:28.697404+00:00
-- url     : https://prove2.me/theorems/3a91dac5-5fd9-50d2-8951-59b7f2692cdd
-- title:
--   Lin Rec: aeval diff
-- statement:
--   The Lin Rec construction uses the aeval diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundOfNatDegree.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundOfNatDegree.lean#L28-L34

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_f3.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundOfNatDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LinRec

theorem GlobalTheory.CompanionTheory.LinRec.aeval_diff (q : ℂ[X]) (z : ℂ) (u : ℕ → ℂ) (hu : aeval shift ((X - C z) * q) u = 0) :
    aeval shift q (fun i => u (i + 1) - z * u i) = 0 := by sorry
