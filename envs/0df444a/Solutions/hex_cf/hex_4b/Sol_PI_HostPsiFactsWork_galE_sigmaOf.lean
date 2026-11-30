-- Prove2me | solution 1 for PI.HostPsiFactsWork.galE_sigmaOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:06:35.607238+00:00
-- url     : https://prove2.me/submissions/a666910c-8aaa-41ff-9353-2a8a91f4d761

import Definitions.hex_1b.hex_04.Def_Formalism_PeriodIntegrals_EtaHostFacts
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_05.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_EmbMemCmType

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
theorem _root_.solution (H : Host R) (g : R.GG) :
    H.galE (H.sigmaOf g) = g :=
  show H.gal ((H.gal).symm g) = g from
    MulEquiv.apply_symm_apply _ _
end PI.HostPsiFactsWork
