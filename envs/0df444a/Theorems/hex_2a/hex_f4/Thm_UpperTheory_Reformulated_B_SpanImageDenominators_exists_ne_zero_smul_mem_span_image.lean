-- Prove2me | Theorems.hex_2a.hex_f4.Thm_UpperTheory_Reformulated_B_SpanImageDenominators_exists_ne_zero_smul_mem_span_image
-- name    : UpperTheory.Reformulated.B.SpanImageDenominators.exists_ne_zero_smul_mem_span_image
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:52.701108+00:00
-- url     : https://prove2.me/theorems/2af465da-8d2b-48f5-abd5-ec53c787fe79
-- title:
--   Span Image Denominators: exists ne zero smul mem span image
-- statement:
--   The Span Image Denominators construction uses the exists ne zero smul mem span image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SpanImageDenominators.lean#L3-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SpanImageDenominators.lean#L3-L31

import Mathlib
import Definitions.hex_4c.hex_1e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpanImageDenominators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.SpanImageDenominators.exists_ne_zero_smul_mem_span_image :
    ∀ {A F M N : Type} [inst : CommRing A]
    [IsDomain A] [inst_2 : Field F] [inst_3 : Algebra A F] [IsFractionRing A F] [inst_5 : AddCommGroup M]
    [inst_6 : _root_.Module A M] [inst_7 : AddCommGroup N] [inst_8 : _root_.Module A N] [inst_9 : _root_.Module F N]
    [IsScalarTower A F N] (φ : M →ₗ[A] N) (T : Set M),
    ∀ y ∈ Submodule.span F ((⇑φ : M → N) '' T),
      ∃ (d : A), d ≠ (0 : A) ∧ ∃ w ∈ Submodule.span A T, d • y = (φ : M → N) w := by sorry
