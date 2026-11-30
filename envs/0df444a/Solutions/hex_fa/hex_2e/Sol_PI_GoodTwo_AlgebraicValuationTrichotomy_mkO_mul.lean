-- Prove2me | solution 1 for PI.GoodTwo.AlgebraicValuationTrichotomy.mkO_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:41:33.778453+00:00
-- url     : https://prove2.me/submissions/84c6ee7d-e5ed-439b-942b-a851701e743b

import Definitions.hex_59.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_RatIntOfIntegral
import Definitions.hex_14.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_AlgebraMapMkO
import Theorems.hex_f2.hex_dd.Thm_PI_GoodTwo_AlgebraicValuationTrichotomy_algebraMap_mkO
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
theorem _root_.solution (a b c e : ℤ) :
    mkO m a b * mkO m c e = mkO m (a * c - m * b * e) (a * e + b * c + b * e) := by
  apply FaithfulSMul.algebraMap_injective (𝓞 (Kq m)) (Kq m)
  rw [map_mul, algebraMap_mkO, algebraMap_mkO, algebraMap_mkO]
  ext <;> simp <;> push_cast <;> ring
end PI.GoodTwo.AlgebraicValuationTrichotomy
