-- Prove2me | Theorems.hex_48.hex_78.Thm_Kyprianou_Ch08_StageB_sup_impulse_payments_restart_exact
-- name    : Kyprianou.Ch08.StageB.sup_impulse_payments_restart_exact
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:33:43.425233+00:00
-- url     : https://prove2.me/theorems/48782311-06f1-5d53-8104-2ed0ff32a889
-- title:
--   Exact restart of grid dividend payments after their first record
-- statement:
--   After a successful first upward record contact, total impulse payments equal the first dividend plus the payments of the restarted zero-gap policy.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_38.hex_9a.Def_Kyprianou_Ch08_ReflectedSupImpulse
import Theorems.hex_20.hex_af.Thm_Kyprianou_Ch08_StageB_strict_upper_clock_translates_after_safe_prefix
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.sup_impulse_payments_restart_exact {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (w : Ω)
    (x d : ℝ) (hd : 0 < d) (T s : ℝ≥0)
    (hT : tauPlus X (x + d) w = (T : WithTop ℝ≥0))
    (hAt : X T w = x + d)
    (hpre : ∀ u ≤ T, X u w ≤ x + d) :
    let Y := fun u (_ : Unit) => X (T + u) w - X T w
    let B := {v : ℝ | ∃ m : ℕ, v = (m : ℝ) * d ∧
      (m = 0 ∨ tauPlus Y v () ≤ (s : WithTop ℝ≥0))}
    BddAbove B →
    supImpulsePayments X x d (T+s) w = d + supImpulsePayments Y 0 d s () := by sorry
