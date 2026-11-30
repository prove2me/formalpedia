-- Prove2me | Theorems.hex_0e.hex_cd.Thm_GlobalTheory_IntClosedOrder_isIntegralClosure_int
-- name    : GlobalTheory.IntClosedOrder.isIntegralClosure_int
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:37:29.827086+00:00
-- url     : https://prove2.me/theorems/0ecdb6d5-3eb8-48b8-8dd4-40619588d189
-- title:
--   Int Closed Order: is Integral Closure int
-- statement:
--   The Int Closed Order construction uses the is Integral Closure int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrallyClosedFiniteDedekindClassFinite.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrallyClosedFiniteDedekindClassFinite.lean#L14-L21

import Mathlib
import Definitions.hex_1c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrallyClosedFiniteDedekindClassFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntClosedOrder

theorem GlobalTheory.IntClosedOrder.isIntegralClosure_int (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Module.Finite ℤ A] : IsIntegralClosure A ℤ (FractionRing A) := by sorry
