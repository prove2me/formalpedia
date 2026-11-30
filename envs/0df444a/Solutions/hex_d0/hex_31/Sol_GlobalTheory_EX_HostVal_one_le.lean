-- Prove2me | solution 1 for GlobalTheory.EX.HostVal.one_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:42:33.275142+00:00
-- url     : https://prove2.me/submissions/c2c04829-837f-4928-9c6f-b71058791005

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_c3.hex_3e.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdNegOneZpow
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Theorems.hex_cb.hex_ae.Thm_GlobalTheory_EX_HostVal_J_le
import Theorems.hex_bf.hex_2f.Thm_Formalism_MainNotions_FamCore_one_le_J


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
open GlobalTheory.EX.HostVal
variable {s : Scale} {C8 : ℝ} {R : Ranks} {H : Host R}
namespace GlobalTheory.EX.HostVal
theorem _root_.solution (h : HostVal s C8 H) : 1 ≤ C8 := s.one_le_J.trans h.J_le
end GlobalTheory.EX.HostVal
