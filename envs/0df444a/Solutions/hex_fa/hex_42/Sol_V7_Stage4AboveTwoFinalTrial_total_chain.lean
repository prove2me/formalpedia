-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.total_chain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:30:49.870577+00:00
-- url     : https://prove2.me/submissions/cccd587f-52f6-413a-b135-aaa96858a347

import Definitions.hex_eb.hex_03.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Semantics
import Definitions.hex_6e.hex_57.Def_V7_Proofs_Stage3BelowTwoS3F_Ledger
import Definitions.hex_45.hex_1f.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Ledger
import Theorems.hex_95.hex_91.Thm_V7_Stage4AboveTwoFinalTrial_phaseOneTrace_lastD
import Theorems.hex_63.hex_d6.Thm_V7_Stage4AboveTwoFinalTrial_phaseOne_chain
import Theorems.hex_36.hex_40.Thm_V7_Stage4AboveTwoFinalTrial_phaseTwo_chain
import Theorems.hex_86.hex_9f.Thm_V7_Stage3BelowTwoS3F_chainChecks_append
import Theorems.hex_f6.hex_13.Thm_V7_Stage3BelowTwoS3F_phaseOneTrace_lastD
import Theorems.hex_09.hex_9f.Thm_V7_Stage3BelowTwoS3F_phaseOne_chain
import Theorems.hex_46.hex_4a.Thm_V7_Stage3BelowTwoS3F_phaseTwoObs_zero
import Theorems.hex_7f.hex_b9.Thm_V7_Stage3BelowTwoS3F_phaseTwo_chain
import Theorems.hex_2a.hex_89.Thm_V7_Stage4AboveTwoFinalTrial_phaseTwoObs_zero
attribute [local simp] V7.Stage3BelowTwoS3F.phaseTwoObs_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.phaseTwoObs_zero



set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
open V7.Stage3BelowTwoS3F
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (m₂ : ℕ) :
    chainChecks (phaseOneObs p eps M D x0 oracle 0)
      (phaseOneNewTrace p eps M D x0 oracle (nF p eps M D) ++
        phaseTwoNewTrace p eps M D x0 oracle m₂) =
      allChecks p eps M D x0 oracle (nF p eps M D) m₂ := by
  rw [chainChecks_append, phaseOneTrace_lastD, phaseOne_chain]
  rw [← phaseTwoObs_zero, phaseTwo_chain]
  rfl
end V7.Stage4AboveTwoFinalTrial
