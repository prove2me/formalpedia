-- Prove2me | solution 1 for GlobalTheory.T.sizes_exists_Y_bounds_host_g_mem_Icc_Y_two_mul_Y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:11:36.05883+00:00
-- url     : https://prove2.me/submissions/22f303ea-0ff3-49c3-aef0-1a25901f2d56

import Mathlib
import Definitions.hex_7d.hex_78.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowTypePrimes
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_0d.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowTypePrimesStatement
import Theorems.hex_67.hex_99.Thm_GlobalTheory_EX_szRow_typePrimes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : SzRow (fun C D L => (∃ Y : ℝ, ((D.R.k : ℝ) * L.sc.b) ^ 8 ≤ Y ∧ (D.R.N D.R.m : ℝ) ^ 4 * (condE D : ℝ) ^ C.P.CY ≤ Y ^ ((1 : ℝ) / 4) ∧ Real.log Y ≤ C.P.CYL * L.sc.L ∧ ∀ i, Y ≤ (D.host.g i : ℝ) ∧ (D.host.g i : ℝ) ≤ 2 * Y)) := by
  first | exact @GlobalTheory.EX.szRow_typePrimes | exact GlobalTheory.EX.szRow_typePrimes | (intros; apply GlobalTheory.EX.szRow_typePrimes <;> assumption)
end _root_.GlobalTheory.T
