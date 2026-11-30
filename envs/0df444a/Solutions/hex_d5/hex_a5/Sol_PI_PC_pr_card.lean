-- Prove2me | solution 1 for PI.PC.pr_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:20:13.5029+00:00
-- url     : https://prove2.me/submissions/d0471968-7d21-4212-919c-538cac239b22

import Mathlib
import Definitions.hex_da.hex_69.Def_Formalism_PeriodIntegrals_PrimeCount
import Definitions.hex_f1.hex_46.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_PrimeCountBoundOf
import Definitions.hex_61.hex_1e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_SmallLoop
import Definitions.hex_71.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChebyshevPrimeBounds_CountSuccLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.PC
open Real
namespace PI.PC
theorem _root_.solution (y : ℝ) : (pr y).card = Nat.count Nat.Prime (⌊y⌋₊ + 1) := by
  rw [Nat.count_eq_card_filter_range]
  rfl
end PI.PC
