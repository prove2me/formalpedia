-- Prove2me | solution 1 for GlobalTheory.EX.PairWin.z_log_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:14:28.164569+00:00
-- url     : https://prove2.me/submissions/b61e0f0d-7540-4f2a-b025-27fa0a1558b9

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_c3.hex_3e.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdNegOneZpow
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Theorems.hex_c9.hex_4d.Thm_GlobalTheory_EX_PairWin_one_lt
import Theorems.hex_39.hex_e7.Thm_GlobalTheory_EX_PairWin_rpow_le
import Theorems.hex_32.hex_2e.Thm_GlobalTheory_EX_PairWin_log_le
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
theorem _root_.solution {s : Scale} {Y : ℝ} (h : PairWin s Y) :
    Y ^ (s.eps / 5) * Real.log Y ^ 2 ≤ s.x ^ (s.eps / 5) * Real.log s.x ^ 2 := by
  have h0 : 0 ≤ Real.log Y := Real.log_nonneg h.one_lt.le
  have h1 := h.rpow_le (a := s.eps / 5) (by linarith [s.eps_pos])
  exact mul_le_mul h1 (pow_le_pow_left₀ h0 h.log_le 2) (sq_nonneg _)
    (Real.rpow_nonneg (by linarith [s.one_lt_alt]) _)
end PairWin
end GlobalTheory.EX
