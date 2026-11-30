-- Prove2me | solution 1 for PI.AmpRootCommon.pt_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:37:41.805745+00:00
-- url     : https://prove2.me/submissions/a757e273-e86a-451d-9b91-2ac925043645

import Definitions.hex_48.hex_f9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_FlagMatLower
import Definitions.hex_a3.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_PtEntryNeZeroImp
import Definitions.hex_0c.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_SuperdiagPairingAdjacent
import Definitions.hex_a4.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootSubgroupBasics_NegOnePowMulSelf
import Theorems.hex_ff.hex_8f.Thm_P2M_PI_AmpRootCommon_pt__invol_817c08619e32
import Theorems.hex_01.hex_1e.Thm_PI_AmpRootCommon_pv_adj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.AmpRootCommon
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace PI.AmpRootCommon
theorem _root_.solution (p : Point ℂ (r + 1)) (i i1 : Fin (r + 1)) (hi1 : i1.val = i.val + 1) :
    ((ptσ p i1).val + 1 = (ptσ p i).val ∧ ptζ p (ptσ p i1) = - ptζ p (ptσ p i)) ∨
      (ptσ p i).val < (ptσ p i1).val := by
  have hs := p.2.2
  have hi1lt := i1.isLt
  rcases pv_adj p.1 p.2.1 i.val (by rw [hs]; omega) with ⟨h1, h2⟩ | h1
  · left
    have hv : pv p.1 i1.val = pv p.1 (i.val + 1) := by rw [hi1]
    refine ⟨by show pv p.1 i1.val + 1 = pv p.1 i.val; rw [hv]; exact h1, ?_⟩
    unfold ptζ
    rw [ptσ_invol p i1, ptσ_invol p i]
    show (-1 : ℂ) ^ (r - i1.val) * ptEntry p.1 (pv p.1 i1.val) i1.val =
      -((-1 : ℂ) ^ (r - i.val) * ptEntry p.1 (pv p.1 i.val) i.val)
    rw [hv, hi1, h2]
    have hr : r - i.val = (r - (i.val + 1)) + 1 := by omega
    rw [hr, pow_succ]
    ring
  · right
    show pv p.1 i.val < pv p.1 i1.val
    rw [hi1]
    exact h1
end PI.AmpRootCommon
