-- Prove2me | Theorems.hex_18.hex_f7.Thm_GlobalTheory_Shin_rootSum_map_frobeniusPow
-- name    : GlobalTheory.Shin.rootSum_map_frobeniusPow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:24:29.692457+00:00
-- url     : https://prove2.me/theorems/18f776c0-0aeb-54ec-bfb7-785677b16acb
-- title:
--   Shin: root Sum map frobenius Pow
-- statement:
--   The Shin construction uses the root Sum map frobenius Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSumMapFrobeniusPow.lean#L12-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RootSumMapFrobeniusPow.lean#L12-L31

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_4d.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootSumMapFrobeniusPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
open GlobalTheory GlobalTheory.Shin
open Polynomial SemidirectProduct
open scoped Classical

theorem GlobalTheory.Shin.rootSum_map_frobeniusPow : ∀ (F : Type) [Field F] [Finite F] (θ : AlgebraicClosure F →* ℂ) (t : F →+* F) (j : ℕ), (∀ x, t x = x ^ (ringChar F ^ j)) → ∀ (k : ℕ) (P : F[X]), _root_.GlobalTheory.CuspGL.rootSum θ k (P.map t) = _root_.GlobalTheory.CuspGL.rootSum θ (k * ringChar F ^ j) P := by sorry
