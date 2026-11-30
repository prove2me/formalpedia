-- Prove2me | Theorems.hex_41.hex_06.Thm_Kyprianou_Ch06_WorkerC_contactCountShiftAdditivity
-- name    : Kyprianou.Ch06.WorkerC.contactCountShiftAdditivity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:44:09.133856+00:00
-- url     : https://prove2.me/theorems/41063fb4-cf6f-507d-a8a1-571d25685b11
-- title:
--   Additivity of locally finite contact counts under time shift
-- statement:
--   A locally finite positive contact count on (0,a+b] splits into the count on (0,a] and the count of positive shifted contacts in (0,b].
-- source:
--   Kyprianou (2006), Definition 6.1 and Theorem 6.7(ii).

import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.contactCountShiftAdditivity (C : Set NNReal) (hfin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
    (a b : NNReal) :
    (C ∩ Ioc 0 (a+b)).ncard =
      (C ∩ Ioc 0 a).ncard +
        ({r : NNReal | 0 < r ∧ r ≤ b ∧ a+r ∈ C}).ncard := by
  sorry
