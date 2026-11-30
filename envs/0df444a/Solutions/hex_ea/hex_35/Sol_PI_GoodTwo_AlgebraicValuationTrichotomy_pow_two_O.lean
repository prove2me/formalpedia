-- Prove2me | solution 1 for PI.GoodTwo.AlgebraicValuationTrichotomy.pow_two_O
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:10:19.838657+00:00
-- url     : https://prove2.me/submissions/6378e971-880e-47d4-b1a1-f0049c62d600

import Definitions.hex_59.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_RatIntOfIntegral
import Definitions.hex_14.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_AlgebraMapMkO
import Theorems.hex_f2.hex_dd.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_algebraMap_mkO
import Theorems.hex_fa.hex_2e.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_mkO_mul
import Theorems.hex_84.hex_fd.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_one_O
import Theorems.hex_76.hex_25.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_two_O
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.GoodTwo.AlgebraicValuationTrichotomy.algebraMap_mkO

set_option autoImplicit false
noncomputable section
open PI PI.GoodTwo PI.GoodTwo.AlgebraicValuationTrichotomy
open NumberField QuadraticAlgebra
variable (m : ℕ) [Fact (∀ r : ℚ, r ^ 2 ≠ -(m : ℚ) + 1 * r)]
namespace PI.GoodTwo.AlgebraicValuationTrichotomy
theorem _root_.solution (h : ℕ) : (2 : 𝓞 (Kq m)) ^ h = mkO m (2 ^ h) 0 := by
  induction h with
  | zero => simp [one_O]
  | succ k ih =>
    rw [pow_succ, ih, two_O, mkO_mul]
    congr 1 <;> ring
end PI.GoodTwo.AlgebraicValuationTrichotomy
