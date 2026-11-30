-- Prove2me | Theorems.hex_1f.hex_b0.Thm_UpperTheory_Reformulated_B_Qk64_diag_mul
-- name    : UpperTheory.Reformulated.B.Qk64.diag_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:25:50.880168+00:00
-- url     : https://prove2.me/theorems/1fb094b6-fed4-43d9-83ce-dabd1105bff3
-- title:
--   Qk64: diag mul
-- statement:
--   The Qk64 construction uses the diag mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsFurtherTer.lean#L3-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsFurtherTer.lean#L3-L13

import Mathlib
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherTer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qk64.diag_mul :
    ∀ {n : ℕ} {Q : Type} [inst : CommRing Q]
    (a b : Matrix (Fin n) (Fin n) Q),
    (∀ (i j : Fin n), i < j → a i j = (0 : Q)) →
      (∀ (i j : Fin n), i < j → b i j = (0 : Q)) → ∀ (i : Fin n), (a * b) i i = a i i * b i i := by sorry
