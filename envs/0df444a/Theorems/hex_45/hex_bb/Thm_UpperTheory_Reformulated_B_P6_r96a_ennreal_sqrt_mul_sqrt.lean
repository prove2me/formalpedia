-- Prove2me | Theorems.hex_45.hex_bb.Thm_UpperTheory_Reformulated_B_P6_r96a_ennreal_sqrt_mul_sqrt
-- name    : UpperTheory.Reformulated.B.P6.r96a.ennreal_sqrt_mul_sqrt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:11:54.491962+00:00
-- url     : https://prove2.me/theorems/45bbedfe-d4ed-5ef2-b6ed-2664c3338c79
-- title:
--   r96a: ennreal sqrt mul sqrt
-- statement:
--   The r96a construction uses the ennreal sqrt mul sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SchwartzBilinear/EnnrealRpowTwoEqSq.lean#L7-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SchwartzBilinear/EnnrealRpowTwoEqSq.lean#L7-L10

import Mathlib
import Definitions.hex_d1.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SchwartzBilinear_EnnrealRpowTwoEqSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Reformulated UpperTheory.Reformulated.B UpperTheory.Reformulated.B.P6 UpperTheory.Reformulated.B.P6.r96a
open scoped MeasureTheory ENNReal LE HPow NPow Monoid Semiring CommSemiring HMul Distrib OfNat

theorem UpperTheory.Reformulated.B.P6.r96a.ennreal_sqrt_mul_sqrt (x : ENNReal) : x ^ (1/2 : ℝ) * x ^ (1/2 : ℝ) = x := by sorry
