-- Prove2me | Theorems.hex_29.hex_64.Thm_PI_SzEatI_W_core
-- name    : PI.SzEatI.W.core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:59:42.79875+00:00
-- url     : https://prove2.me/theorems/296449d8-684b-57cf-9663-64ec932ef501
-- title:
--   W: core
-- statement:
--   The W construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/ExpPowEq.lean#L25-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/SizeAbsorption/ExpPowEq.lean#L25-L156

import Definitions.hex_b7.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_Development
import Definitions.hex_7b.hex_79.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeAbsorption_ExpPowEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.SzEatI PI.SzEatI.W
open Formalism.BasicNotions Formalism.MainNotions.G

theorem PI.SzEatI.W.core (x w E n N d1 d2 a b Y : ℝ) (hx : 1 < x) (hE : 0 ≤ E)
    (hW : 1 + |Real.log ((2 + |d1| + 2 * |d2|) * (10 + 4 * E) ^ 2)| + 18 + 4 * E ≤ w)
    (hl : Real.log x ≤ E * w) (hn1 : 1 ≤ n) (hn : n ≤ x ^ 3) (hN1 : 1 ≤ N)
    (hN : N ^ 2 ≤ Real.exp (w ^ 2))
    (hb : b = Real.exp (w ^ 6)) (ha : a = x * b) (hY : Y = x * n * Real.exp (w ^ 2)) :
    0 ≤ N ^ 2 * (Real.log (8 * n * N * a) + Real.log Y) + |d1| * N ^ 2 * Real.log (2 * a) +
        2 * |d2| * Real.log (2 * a) ^ 2 ∧
      Y * (N ^ 2 * (Real.log (8 * n * N * a) + Real.log Y) + |d1| * N ^ 2 * Real.log (2 * a) +
        2 * |d2| * Real.log (2 * a) ^ 2) ≤ b ∧
      1 < Y ∧ 1 ≤ Real.log Y := by sorry
