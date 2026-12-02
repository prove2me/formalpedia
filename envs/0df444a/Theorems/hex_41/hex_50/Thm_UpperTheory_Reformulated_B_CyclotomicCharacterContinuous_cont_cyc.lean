-- Prove2me | Theorems.hex_41.hex_50.Thm_UpperTheory_Reformulated_B_CyclotomicCharacterContinuous_cont_cyc
-- name    : UpperTheory.Reformulated.B.CyclotomicCharacterContinuous.cont_cyc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:37:33.428146+00:00
-- url     : https://prove2.me/theorems/41500fad-498d-5c3d-98fd-7edc1622a2ef
-- title:
--   Cyclotomic Character Continuous: cont cyc
-- statement:
--   The Cyclotomic Character Continuous construction uses the cont cyc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CyclotomicCharacterContinuous.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CyclotomicCharacterContinuous.lean#L32-L40

import Mathlib
import Definitions.hex_2d.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CyclotomicCharacterContinuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.CyclotomicCharacterContinuous.cont_cyc :
    ∀ (F Ω : Type) [inst : Field F] [NumberField F] [inst_2 : Field Ω] [inst_3 : Algebra F Ω] (l : ℕ)
      [inst_4 : Fact (Nat.Prime l)],
      Continuous (⇑(UpperTheory.Reformulated.B.CyclotomicCharacterContinuous.cycBar F Ω l) : UpperTheory.Reformulated.B.CyclotomicCharacterContinuous.G F Ω → (UpperTheory.Reformulated.B.CyclotomicCharacterContinuous.Qbar l)ˣ) := by sorry
