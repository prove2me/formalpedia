-- Prove2me | Theorems.hex_14.hex_f4.Thm_UpperTheory_discriminant_mul_integral_mem
-- name    : UpperTheory.discriminant_mul_integral_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:30:47.820701+00:00
-- url     : https://prove2.me/theorems/14f4fae0-7547-5fc1-9c9a-bd4afcadc9f0
-- title:
--   Upper Theory: discriminant mul integral mem
-- statement:
--   The Upper Theory construction uses the discriminant mul integral mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DiscriminantMulIntegralMem.lean#L11-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DiscriminantMulIntegralMem.lean#L11-L60

import Mathlib
import Definitions.hex_cb.hex_cd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DiscriminantMulIntegralMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.discriminant_mul_integral_mem :
    ∀ (K : Type) [Field K] [CharZero K] (σ : K →+* K) (w y : K) (t n : ℤ), w + σ w = (t : K) → w * σ w = (n : K) → IsIntegral ℤ y → y ∈ IntermediateField.adjoin ℚ {w} → ∃ a b : ℤ, ((t ^ 2 - 4 * n : ℤ) : K) * y = (a : K) + (b : K) * w := by sorry
