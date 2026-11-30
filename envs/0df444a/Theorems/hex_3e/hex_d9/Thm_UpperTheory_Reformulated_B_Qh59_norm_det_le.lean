-- Prove2me | Theorems.hex_3e.hex_d9.Thm_UpperTheory_Reformulated_B_Qh59_norm_det_le
-- name    : UpperTheory.Reformulated.B.Qh59.norm_det_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:25:39.442107+00:00
-- url     : https://prove2.me/theorems/3ed94a68-da75-5848-8b91-331cee18da10
-- title:
--   Qh59: norm det le
-- statement:
--   The Qh59 construction uses the norm det le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormDetLeAlt.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormDetLeAlt.lean#L7-L27

import Mathlib
import Definitions.hex_0d.hex_22.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormDetLeAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qh59.norm_det_le :
    ∀ {l : ℕ} [inst : Fact (Nat.Prime l)] (ι : UpperTheory.Reformulated.B.Qh59.Qbar l ≃+* ℂ) {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
      (R : ℝ),
      (1 : ℝ) ≤ R →
        (∀ (i j : Fin n), ‖(ι.symm : ℂ → UpperTheory.Reformulated.B.Qh59.Qbar l) (M i j)‖ ≤ R) →
          ‖(ι.symm : ℂ → UpperTheory.Reformulated.B.Qh59.Qbar l) M.det‖ ≤ R ^ n := by sorry
