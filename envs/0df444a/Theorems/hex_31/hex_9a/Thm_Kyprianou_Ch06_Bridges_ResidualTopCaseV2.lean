-- Prove2me | Theorems.hex_31.hex_9a.Thm_Kyprianou_Ch06_Bridges_ResidualTopCaseV2
-- name    : Kyprianou.Ch06.Bridges.ResidualTopCaseV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T16:40:44.276679+00:00
-- url     : https://prove2.me/theorems/319ab795-6cdf-5516-8499-17059d5fae2f
-- title:
--   Top versus finite residual lifetime cases
-- statement:
--   If life is top the tail residual is top; if life is finite coe then the residual is the finite tsub and restores via addition, with ordering.
-- source:
--   Strict-tail helper for e7998f18 tail residual: splits if life=top then top else finite tsub. Uses if_pos/if_neg, untopD_coe, tsub_add_cancel_of_le with WithTop.coe_add, tsub_le_self.

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open Set MeasureTheory

theorem Kyprianou.Ch06.Bridges.ResidualTopCaseV2 (l : WithTop NNReal) (s : NNReal) : (l = ⊤ → (if l = ⊤ then (⊤ : WithTop NNReal) else ((l.untopD 0 - s : NNReal) : WithTop NNReal)) = ⊤) ∧ (∀ r : NNReal, l = (r : WithTop NNReal) → (if l = ⊤ then (⊤ : WithTop NNReal) else ((l.untopD 0 - s : NNReal) : WithTop NNReal)) = ((r - s : NNReal) : WithTop NNReal)) ∧ (∀ r : NNReal, l = (r : WithTop NNReal) → s ≤ r → ((r - s : NNReal) : WithTop NNReal) + (s : WithTop NNReal) = (r : WithTop NNReal)) ∧ (∀ r : NNReal, l = (r : WithTop NNReal) → s ≤ r → s ≤ r ∧ r - s ≤ r) := by sorry
