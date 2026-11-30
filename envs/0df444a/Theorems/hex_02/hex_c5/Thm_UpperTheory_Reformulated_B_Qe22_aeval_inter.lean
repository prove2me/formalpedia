-- Prove2me | Theorems.hex_02.hex_c5.Thm_UpperTheory_Reformulated_B_Qe22_aeval_inter
-- name    : UpperTheory.Reformulated.B.Qe22.aeval_inter
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:31.115705+00:00
-- url     : https://prove2.me/theorems/02c50f40-b207-4c5d-92b1-734627b23e66
-- title:
--   Qe22: aeval inter
-- statement:
--   The Qe22 construction uses the aeval inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AevalInter.lean#L3-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AevalInter.lean#L3-L25

import Mathlib
import Definitions.hex_0a.hex_38.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalInter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qe22.aeval_inter :
    ∀ {M N : Type} [inst : AddCommGroup M] [inst_1 : _root_.Module ℂ M]
    [inst_2 : AddCommGroup N] [inst_3 : _root_.Module ℂ N] (f : M →ₗ[ℂ] N) (T : Module.End ℂ M) (T' : Module.End ℂ N),
    (∀ (x : M), (f : M → N) ((T : M → M) x) = (T' : N → N) ((f : M → N) x)) →
      ∀ (p : Polynomial ℂ) (x : M),
        (f : M → N) (((Polynomial.aeval T : Polynomial ℂ → Module.End ℂ M) p : M → M) x) =
          ((Polynomial.aeval T' : Polynomial ℂ → Module.End ℂ N) p : N → N) ((f : M → N) x) := by sorry
