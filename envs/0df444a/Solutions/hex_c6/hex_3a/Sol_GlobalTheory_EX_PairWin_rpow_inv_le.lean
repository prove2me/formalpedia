-- Prove2me | solution 1 for GlobalTheory.EX.PairWin.rpow_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:44:43.366513+00:00
-- url     : https://prove2.me/submissions/1849c924-2410-4ace-bb8e-31c049f4ac18

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_c3.hex_3e.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdNegOneZpow
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Theorems.hex_bf.hex_2f.Thm_Formalism_MainNotions_FamCore_one_le_J
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution {s : Scale} {Y C : ℝ} (h : PairWin s Y) (hJ : s.J ≤ C) : s.x ^ (1 / C) ≤ Y :=
  (Real.rpow_le_rpow_of_exponent_le s.one_lt_alt.le
    (one_div_le_one_div_of_le (lt_of_lt_of_le one_pos s.one_le_J) hJ)).trans h.1
end PairWin
end GlobalTheory.EX
