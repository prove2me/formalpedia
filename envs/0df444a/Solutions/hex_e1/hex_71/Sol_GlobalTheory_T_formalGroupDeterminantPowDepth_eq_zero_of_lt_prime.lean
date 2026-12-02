-- Prove2me | solution 1 for GlobalTheory.T.formalGroupDeterminantPowDepth_eq_zero_of_lt_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:08:44.484218+00:00
-- url     : https://prove2.me/submissions/913c2493-6177-4f6d-854f-c2f65e35d512

import Mathlib
import Definitions.hex_5a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDeterminantPowDepthEqZeroOfLtPrime
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_32.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDeterminantPowDepthEqZeroOfLtPrimeStatement
import Theorems.hex_c2.hex_14.Thm_GlobalTheory_FGDepth_detDepth_eq_zero_of_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] [CharZero C] (v : AddValuation C (WithTop ℝ)) (p : ℕ), p.Prime → v (p : C) = 1 → ∀ (i d c : ℕ) (G : LogFGL v d) (u : Fin i → Fin d → C), IsSatFrame v u → c < p → detDepth G u c = 0 := by
  first | exact @GlobalTheory.FGDepth.detDepth_eq_zero_of_lt | exact GlobalTheory.FGDepth.detDepth_eq_zero_of_lt | (intros; apply GlobalTheory.FGDepth.detDepth_eq_zero_of_lt <;> assumption)
end _root_.GlobalTheory.T
