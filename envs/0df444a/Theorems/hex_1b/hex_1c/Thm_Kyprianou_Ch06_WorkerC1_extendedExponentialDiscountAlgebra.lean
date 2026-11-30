-- Prove2me | Theorems.hex_1b.hex_1c.Thm_Kyprianou_Ch06_WorkerC1_extendedExponentialDiscountAlgebra
-- name    : Kyprianou.Ch06.WorkerC1.extendedExponentialDiscountAlgebra
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:59:17.99318+00:00
-- url     : https://prove2.me/theorems/1b1cf57a-1fe1-54a9-874a-1206d023b36e
-- title:
--   Algebra and measurability of the extended exponential discount
-- statement:
--   The extended exponential discount is measurable, antitone, bounded between zero and one, equals one at zero and zero at infinity, and is multiplicative under extended addition.
-- source:
--   Extended nonnegative time and real exponential identities.

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.extendedExponentialDiscountAlgebra :
    let f (s : WithTop NNReal) : Real :=
      if s = ⊤ then 0 else Real.exp (-(((s.untopD 0 : NNReal) : Real)))
    Measurable f ∧ Antitone f ∧ (∀ s, 0 ≤ f s ∧ f s ≤ 1) ∧
      f 0 = 1 ∧ f ⊤ = 0 ∧ ∀ a b, f (a+b) = f a*f b := by
  sorry
