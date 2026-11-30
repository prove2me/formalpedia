-- Prove2me | Theorems.hex_43.hex_b6.Thm_UpperTheory_Reformulated_B_Gs1_lapD_mul
-- name    : UpperTheory.Reformulated.B.Gs1.lapD_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:28.389628+00:00
-- url     : https://prove2.me/theorems/43b6f59c-2f29-4a97-b931-13294f7d8dfc
-- title:
--   Gs1: lap D mul
-- statement:
--   The Gs1 construction uses the lap D mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/PartialDerivMonomialLaplace.lean#L56-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/PartialDerivMonomialLaplace.lean#L56-L78

import Mathlib
import Definitions.hex_5d.hex_37.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PartialDerivMonomialLaplace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Gs1.lapD_mul :
    ∀ {n : ℕ} (a : Fin n) (f g : UpperTheory.Reformulated.B.Gs1.FR n),
      (UpperTheory.Reformulated.B.Gs1.lapD a : UpperTheory.Reformulated.B.Gs1.FR n → UpperTheory.Reformulated.B.Gs1.FR n) (f * g) =
        (UpperTheory.Reformulated.B.Gs1.lapD a : UpperTheory.Reformulated.B.Gs1.FR n → UpperTheory.Reformulated.B.Gs1.FR n) f * g +
          f * (UpperTheory.Reformulated.B.Gs1.lapD a : UpperTheory.Reformulated.B.Gs1.FR n → UpperTheory.Reformulated.B.Gs1.FR n) g := by sorry
