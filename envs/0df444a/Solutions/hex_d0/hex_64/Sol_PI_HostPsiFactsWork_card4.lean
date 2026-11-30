-- Prove2me | solution 1 for PI.HostPsiFactsWork.card4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:42:41.479286+00:00
-- url     : https://prove2.me/submissions/ff44e277-08d4-4893-a853-30fcce17f54e

import Definitions.hex_1b.hex_04.Def_Formalism_PeriodIntegrals_EtaHostFacts
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_05.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTypeEmbeddings_EmbMemCmType
import Theorems.hex_0a.hex_d8.Thm_Formalism_HC_Frame_two_pow_dvd_ord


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
theorem _root_.solution : PI.EtaHostFacts.Card4 := by
  intro hc R H
  rw [Fintype.card_eq_nat_card, (hc R H).1]
  have h4 : 4 ∣ 2 ^ R.e := (show (2 : ℕ) ^ 2 ∣ 2 ^ R.e from pow_dvd_pow 2 H.two_le_e)
  have h5 : 2 ^ R.e ∣ R.ord := R.toFrame.two_pow_dvd_ord
  exact (h4.trans h5).mul_left 2
end PI.HostPsiFactsWork
