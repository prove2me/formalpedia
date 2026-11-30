-- Prove2me | Theorems.hex_46.hex_b2.Thm_APFPaper5_K3_Connections_counted_numbers_leave_a_sign
-- name    : APFPaper5.K3.Connections.counted_numbers_leave_a_sign
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-17T04:33:55.825722+00:00
-- url     : https://prove2.me/theorems/46b21bb0-5a52-49c6-ab77-404f542d2c58
-- title:
--   counted numbers leave a sign
-- statement:
--   Result: counted numbers leave a sign. All parameters and hypotheses are retained in the declaration below.
--
--   ```lean
--   theorem counted_numbers_leave_a_sign {u v u' v' : ℝ} (hu : u * u = u' * u') (hv : v * v = v' * v') :
--       u * v = u' * v' ∨ u * v = -(u' * v')
--   ```
--
--   Module context and limits: For a supplied finite real table, single basis reads fix its diagonal and symmetric pair reads determine the remaining entries. A quadratic bill on the unit circle is flat exactly when its cross price is zero; positive cross price fixes the minimizing table, not a unique signed vector. These are algebraic table and circle results, not constructed physical states, chances, or prices.
--
--   Source scope parameters:
--
--   ```lean
--   variable {ι : Type*} [Fintype ι] [DecidableEq ι]
--   ```
--
--   Public reference result; this record does not establish Foundation admission, physical K1–K4 closure, a forced transfer or Born-rule derivation.
-- source:
--   ['Theorems.Thm_APFPaper5_K3_free_number_on_each_connection:377; pullbacks v46; source SHA-256 9a7e70cb6a988b5fe9640fbbbd2eb2106425cc5f870aa5a31e48706f7f67de9d']

import Definitions.hex_26.hex_e0.Def_APFPaper5_K3_free_number_on_each_connection_Vocabulary
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Algebra.Order.Ring.Cast
set_option autoImplicit false

theorem APFPaper5.K3.Connections.counted_numbers_leave_a_sign :
∀ {u v u' v' : Real}
  (hu :
    @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u u)
      (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u' u'))
  (hv :
    @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) v v)
      (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) v' v')),
  Or
    (@Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u v)
      (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u' v'))
    (@Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u v)
      (@Neg.neg.{0} Real Real.instNeg (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) u' v'))) := by sorry
