-- Prove2me | solution 1 for GlobalTheory.EX.PairWin.log_div_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:42:03.210545+00:00
-- url     : https://prove2.me/submissions/0d023af4-447c-4e36-8323-74fdbd42b1f0

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_c3.hex_3e.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdNegOneZpow
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab NumberField
namespace GlobalTheory.EX
namespace PairWin
theorem _root_.solution {s : Scale} {Y : ℝ} (h : PairWin s Y) : Real.log s.x / s.J ≤ Real.log Y := by
  have hx : 0 < s.x := lt_trans one_pos s.one_lt_alt
  have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx _) h.1
  rw [Real.log_rpow hx] at h1
  calc Real.log s.x / s.J = 1 / s.J * Real.log s.x := by ring
    _ ≤ _ := h1
end PairWin
end GlobalTheory.EX
