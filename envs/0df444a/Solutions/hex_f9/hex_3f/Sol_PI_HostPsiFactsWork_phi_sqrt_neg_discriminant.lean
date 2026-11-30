-- Prove2me | solution 1 for PI.HostPsiFactsWork.phi_sqrt_neg_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:11:15.637591+00:00
-- url     : https://prove2.me/submissions/f6136e54-e783-4213-b438-c8b05a120bd5

import Definitions.hex_05.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_EmbMemCmType
import Definitions.hex_2e.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_OnePsi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits
open PI PI.HostPsiFactsWork
variable {R : Ranks}
namespace PI.HostPsiFactsWork
theorem _root_.solution (H : Host R) :
    H.φ₀ (H.sqd) = Complex.I * (Real.sqrt (H.d : ℝ) : ℂ) := H.φ₀_mem
end PI.HostPsiFactsWork
