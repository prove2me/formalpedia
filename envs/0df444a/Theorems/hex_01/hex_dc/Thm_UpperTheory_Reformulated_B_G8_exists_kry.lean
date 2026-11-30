-- Prove2me | Theorems.hex_01.hex_dc.Thm_UpperTheory_Reformulated_B_G8_exists_kry
-- name    : UpperTheory.Reformulated.B.G8.exists_kry
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:23.402295+00:00
-- url     : https://prove2.me/theorems/01dc1f57-0532-4fba-a550-3346cf7b1577
-- title:
--   G8: exists kry
-- statement:
--   The G8 construction uses the exists kry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/EqZeroOfAevalEqZero.lean#L85-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/EqZeroOfAevalEqZero.lean#L85-L109

import Mathlib
import Definitions.hex_da.hex_43.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqZeroOfAevalEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.G8.exists_kry :
    ∀ {R : Type} [inst : CommRing R] [Finite (MaximalSpectrum R)] {n : ℕ} (g : Matrix (Fin n) (Fin n) R),
      g.charpoly.Separable → ∃ (v : Fin n → R), IsUnit (UpperTheory.Reformulated.B.G8.kry g v).det := by sorry
