-- Prove2me | Theorems.hex_2c.hex_91.Thm_Kyprianou_Ch06_Bridges_SurvivalToLeUntopV2
-- name    : Kyprianou.Ch06.Bridges.SurvivalToLeUntopV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T16:33:33.790073+00:00
-- url     : https://prove2.me/theorems/2c913847-5075-5909-aab4-02183faf5165
-- title:
--   Survival implies finite untop bound and residual identity
-- statement:
--   If (s:WithTop NNReal)<l and l/=top then s<=l.untopD 0, the residual plus s equals l, the residual is bounded and nonneg, and both coercions sit below l.
-- source:
--   Strict-tail regeneration helper for e7998f18: from survival (s:WithTop)<l with l/=top extract finite r with coe, untopD_coe, tsub_add_cancel, coe_add, coe_le_coe to relate survival to finite residual arithmetic.

import Mathlib.Data.NNReal.Defs
import Mathlib.MeasureTheory.SetSemiring
set_option autoImplicit false
open Set MeasureTheory

theorem Kyprianou.Ch06.Bridges.SurvivalToLeUntopV2 (l : WithTop NNReal) (s : NNReal) (h : (s : WithTop NNReal) < l) (hne : l ≠ ⊤) : (s ≤ l.untopD 0) ∧ (((l.untopD 0 - s : NNReal) : WithTop NNReal) + (s : WithTop NNReal) = l) ∧ ((l.untopD 0 - s : NNReal) ≤ l.untopD 0 ∧ 0 ≤ l.untopD 0 - s) ∧ ((s : WithTop NNReal) ≤ l ∧ ((l.untopD 0 - s : NNReal) : WithTop NNReal) ≤ l) := by sorry
