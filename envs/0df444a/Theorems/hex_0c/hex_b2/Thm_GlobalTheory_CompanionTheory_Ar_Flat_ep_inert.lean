-- Prove2me | Theorems.hex_0c.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ep_inert
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ep_inert
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:25:20.595936+00:00
-- url     : https://prove2.me/theorems/0cb2fd97-d8ad-41f2-8a02-ad3ffa9167e5
-- title:
--   Flat: ep inert
-- statement:
--   The Flat construction uses the ep inert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EpInert.lean#L6-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EpInert.lean#L6-L54

import Mathlib
import Definitions.hex_a4.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EpInert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.ep_inert : ∀ (p N j : ℕ), 2 ≤ p → j ≤ N → HasSum (fun n : ℕ => (if Even (n + 1) then (j : ℝ) else (N : ℝ) - j) / (p : ℝ) ^ (n + 1)) ((j : ℝ) / ((p : ℝ) - 1) + ((N : ℝ) - 2 * j) * p / ((p : ℝ) ^ 2 - 1)) ∧ |((N : ℝ) - 2 * j) * p / ((p : ℝ) ^ 2 - 1)| ≤ N / ((p : ℝ) - 1) := by sorry
