-- Prove2me | Theorems.hex_07.hex_f8.Thm_UpperTheory_Reformulated_B_Qe18_hc_avg
-- name    : UpperTheory.Reformulated.B.Qe18.hc_avg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:34.608388+00:00
-- url     : https://prove2.me/theorems/07f839bb-7640-4583-8154-8b9e85849490
-- title:
--   Qe18: hc avg
-- statement:
--   The Qe18 construction uses the hc avg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/HcAvg.lean#L3-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/HcAvg.lean#L3-L43

import Mathlib
import Definitions.hex_c5.hex_8e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HcAvg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qe18.hc_avg :
    ∀ {k D M : Type} [inst : Field k] [inst_1 : Group D]
    [inst_2 : AddCommGroup M] [inst_3 : _root_.Module k M] (ρ : Representation k D M) (N : Subgroup D),
    (↑N.index : k) ≠ (0 : k) →
      ∀ (z : D → M),
        (∀ (g h : D), z (g * h) = z g + ((ρ : D → M →ₗ[k] M) g : M → M) (z h)) →
          (∀ s ∈ N, z s = (0 : M)) → ∃ (m : M), ∀ (g : D), z g = ((ρ : D → M →ₗ[k] M) g : M → M) m - m := by sorry
