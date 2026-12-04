-- Prove2me | Theorems.hex_41.hex_96.Thm_GlobalTheory_LKRes_ResSplit_vandermonde_integral_of_roots_of_unity
-- name    : GlobalTheory.LKRes.ResSplit.vandermonde_integral_of_roots_of_unity
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:35:36.931797+00:00
-- url     : https://prove2.me/theorems/41966673-439d-5cb4-a5c3-962187d7c293
-- title:
--   Res Split: vandermonde integral of roots of unity
-- statement:
--   The Res Split construction uses the vandermonde integral of roots of unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoefficientsBoundedRootsUnity.lean#L9-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoefficientsBoundedRootsUnity.lean#L9-L56

import Mathlib
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
import Definitions.hex_12.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientsBoundedRootsUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
open GlobalTheory GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
open Matrix

theorem GlobalTheory.LKRes.ResSplit.vandermonde_integral_of_roots_of_unity : ∀ (p : ℕ) [Fact p.Prime] (N r : ℕ), ¬ p ∣ N → ∀ (w : Fin r → PadicAlgCl p), (∀ s, w s ^ N = 1) → Function.Injective w → ∀ (c : Fin r → PadicAlgCl p), (∀ s, ‖∑ j : Fin r, c j * w s ^ (j : ℕ)‖ ≤ 1) → ∀ j, ‖c j‖ ≤ 1 := by sorry
