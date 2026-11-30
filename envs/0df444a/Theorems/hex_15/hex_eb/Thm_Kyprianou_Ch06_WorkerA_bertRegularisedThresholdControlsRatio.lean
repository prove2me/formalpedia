-- Prove2me | Theorems.hex_15.hex_eb.Thm_Kyprianou_Ch06_WorkerA_bertRegularisedThresholdControlsRatio
-- name    : Kyprianou.Ch06.WorkerA.bertRegularisedThresholdControlsRatio
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:16:31.092683+00:00
-- url     : https://prove2.me/theorems/15eb8b3c-9827-58a3-ba3b-d02011bbef5e
-- title:
--   Finite regularised moving threshold controls the Bertoin ratio
-- statement:
--   With positive capped moment A and a uniformly bounded ratio x/A(x) on (0,1), integrability of the capped regularised threshold min(T,x/(4(A(x)+x))) implies integrability of the original ratio.
-- source:
--   Maller (2018), specialised necessity argument.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertRegularisedThresholdControlsRatio (mu : Measure Real) (A : Real → Real) (T C : Real)
    (hT : 0 < T) (hT1 : T ≤ 1) (hC : 0 ≤ C)
    (hA : ∀ x ∈ Ioo (0 : Real) 1, 0 < A x ∧ x/A x ≤ C)
    (hfin : (∫⁻ x in Ioo (0 : Real) 1,
      ENNReal.ofReal (min T (x/(4*(A x+x)))) ∂mu) < ⊤) :
    (∫⁻ x in Ioo (0 : Real) 1, ENNReal.ofReal x / ENNReal.ofReal (A x) ∂mu) < ⊤ := by
  sorry
