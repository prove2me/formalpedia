-- Prove2me | Theorems.hex_33.hex_60.Thm_UpperTheory_Reformulated_B_Qf50_multiset_eq_of_sum
-- name    : UpperTheory.Reformulated.B.Qf50.multiset_eq_of_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:38.991736+00:00
-- url     : https://prove2.me/theorems/3360b414-0269-5e0c-8c6d-4ea7a3bd2b23
-- title:
--   Qf50: multiset eq of sum
-- statement:
--   The Qf50 construction uses the multiset eq of sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsMoreTer.lean#L3-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsMoreTer.lean#L3-L37

import Mathlib
import Definitions.hex_3f.hex_24.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreTer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qf50.multiset_eq_of_sum :
    ∀ {Γ : Type} [inst : Monoid Γ] (s t : Multiset (Γ →* ℂ)),
    (∀ (g : Γ),
        (Multiset.map (fun (f : Γ →* ℂ) ↦ (f : Γ → ℂ) g) s).sum =
          (Multiset.map (fun (f : Γ →* ℂ) ↦ (f : Γ → ℂ) g) t).sum) →
      s = t := by sorry
