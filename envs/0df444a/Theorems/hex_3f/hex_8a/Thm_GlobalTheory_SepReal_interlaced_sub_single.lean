-- Prove2me | Theorems.hex_3f.hex_8a.Thm_GlobalTheory_SepReal_interlaced_sub_single
-- name    : GlobalTheory.SepReal.interlaced_sub_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:52:19.557379+00:00
-- url     : https://prove2.me/theorems/3f8a3ed1-0ac2-5054-ae86-7c9e3e2505bc
-- title:
--   Sep Real: interlaced sub single
-- statement:
--   The Sep Real construction uses the interlaced sub single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsInterlacedSubSingleOfSpread.lean#L6-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsInterlacedSubSingleOfSpread.lean#L6-L48

import Mathlib
import Definitions.hex_72.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ProjExists
import Definitions.hex_b6.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsInterlacedSubSingleOfSpread
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SepReal

theorem GlobalTheory.SepReal.interlaced_sub_single : ∀ {n : ℕ} {ε : Fin (n + 1) → Bool} {lam : Fin (n + 1) → ℝ} {ε' : Fin n → Bool} {mu : Fin n → ℝ},
    GlobalTheory.SepReal.Interlaced ε lam ε' mu → (∀ a c, a ≠ c → 2 ≤ |lam a - lam c|) → (∀ a i, mu i < lam a → mu i + 1 < lam a) →
      (∀ a i, lam a ≠ mu i) → ∀ s, GlobalTheory.SepReal.Interlaced ε (lam - Pi.single s 1) ε' mu := by sorry
