-- Prove2me | solution 1 for PI.GoodTwo.AlgebraicValuationTrichotomy.algebraMap_mkO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:26:31.990117+00:00
-- url     : https://prove2.me/submissions/d1ae5ab0-5526-4fde-a419-ae81cbc6a81e

import Definitions.hex_59.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_RatIntOfIntegral
import Definitions.hex_14.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_AlgebraMapMkO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GoodTwo PI.GoodTwo.AlgebraicValuationTrichotomy
open NumberField QuadraticAlgebra
variable (m : ℕ) [Fact (∀ r : ℚ, r ^ 2 ≠ -(m : ℚ) + 1 * r)]
namespace PI.GoodTwo.AlgebraicValuationTrichotomy
theorem _root_.solution (x y : ℤ) :
    algebraMap (𝓞 (Kq m)) (Kq m) (mkO m x y) = ⟨x, y⟩ := rfl
end PI.GoodTwo.AlgebraicValuationTrichotomy
