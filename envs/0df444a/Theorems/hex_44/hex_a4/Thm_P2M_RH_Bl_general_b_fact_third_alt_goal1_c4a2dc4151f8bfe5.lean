-- Prove2me | Theorems.hex_44.hex_a4.Thm_P2M_RH_Bl_general_b_fact_third_alt_goal1_c4a2dc4151f8bfe5
-- name    : P2M_RH_Bl_general_b_fact_third_alt_goal1_c4a2dc4151f8bfe5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:23:16.712045+00:00
-- url     : https://prove2.me/theorems/44a44af4-0596-402d-a947-880d4bf493b6
-- title:
--   P2 M RH Bl general b fact third alt goal1 c4a2dc4151f8bfe5: P2 M RH Bl general b fact third alt goal1 c4a2dc4151f8bfe5
-- statement:
--   The P2 M RH Bl general b fact third alt goal1 c4a2dc4151f8bfe5 construction uses the P2 M RH Bl general b fact third alt goal1 c4a2dc4151f8bfe5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CapelliComplements/GeneralBFactThird.lean#L5-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CapelliComplements/GeneralBFactThird.lean#L5-L35

import Mathlib
import Definitions.hex_fa.hex_96.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_GeneralBFactThird
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Bl Bl.general_b_fact_third_alt

theorem P2M_RH_Bl_general_b_fact_third_alt_goal1_c4a2dc4151f8bfe5 :
  ∀ {K : Type} [inst : Field.{0} K] [NumberField.{0} K] {n : Nat}
  (R : Submodule.{0, 0} (NumberField.RingOfIntegers.{0} K) (Fin n → K)) (x : Fin n → K),
  Membership.mem.{0, 0} (Submodule.span.{0, 0} K (SetLike.coe.{0, 0} R)) x →
    Exists.{1} fun (d : NumberField.RingOfIntegers.{0} K) ↦
      And (Ne.{1} d 0) (Membership.mem.{0, 0} R (HSMul.hSMul.{0, 0, 0} d x)) := by sorry

alias «Bl».«general_b_fact_third_alt».«goal1» := P2M_RH_Bl_general_b_fact_third_alt_goal1_c4a2dc4151f8bfe5
