-- Prove2me | Theorems.hex_40.hex_ff.Thm_Bl_general_b_fact_upper_variant_goal1
-- name    : Bl.general_b_fact_upper_variant.goal1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T17:34:35.718868+00:00
-- url     : https://prove2.me/theorems/40ffe522-aca7-4f02-b0d8-c4c6dc401c5e
-- title:
--   general b fact upper variant: goal1
-- statement:
--   The general b fact upper variant construction uses the goal1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Lemmata/GeneralBFactUpperVariant/Imports.lean#L7-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Lemmata/GeneralBFactUpperVariant/Imports.lean#L7-L28

import Mathlib
import Definitions.hex_4a.hex_75.Def_Lemmata_GeneralBFactUpperVariant_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_3 u_4
open Bl Bl.general_b_fact_upper_variant

theorem Bl.general_b_fact_upper_variant.goal1 :
  ∀ {LL : Type u_3} {M : Type u_4} [inst : Field.{u_3} LL] [inst_1 : AddCommGroup.{u_4} M]
  [inst_2 : Module.{u_3, u_4} LL M] (T : Module.End.{u_3, u_4} LL M) (a : LL) (y : M),
  Eq.{u_4 + 1} (DFunLike.coe.{u_4 + 1, u_4 + 1, u_4 + 1} T y) (HSMul.hSMul.{u_3, u_4, u_4} a y) →
    ∀ (p : Polynomial.{u_3} LL),
      Eq.{u_4 + 1}
        (DFunLike.coe.{u_4 + 1, u_4 + 1, u_4 + 1}
          (DFunLike.coe.{max (u_4 + 1) (u_3 + 1), u_3 + 1, u_4 + 1} (Polynomial.aeval.{u_3, u_4} T) p) y)
        (HSMul.hSMul.{u_3, u_4, u_4} (Polynomial.eval.{u_3} a p) y) := by sorry
