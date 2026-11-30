-- Prove2me | solution 1 for GlobalTheory.T.sizes_m_mul_Sc_add_etaSz_le_w_mul_L_and_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:11:37.677133+00:00
-- url     : https://prove2.me/submissions/ca5804b3-dc2d-46c4-b54b-bc5446b728c5

import Mathlib
import Definitions.hex_6f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowEtaLeW
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_04.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowEtaLeWStatement
import Theorems.hex_c7.hex_d8.Thm_GlobalTheory_EX_szRow_eta_le_w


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
theorem _root_.solution : SzRow (fun C D L => ((D.R.m : ℝ) * (L.Sc + L.etaSz) ≤ L.sc.w'' D.R.n * L.sc.L) ∧ ((D.R.N D.R.m : ℝ) * L.etaSz ≤ L.de2 * D.R.m * L.sc.w'' D.R.n) ∧ (L.etaSz ^ 2 * D.R.r * L.sc.L ≤ L.de2 * D.R.m * L.sc.w'' D.R.n ^ 2) ∧ ((D.R.k : ℝ) * L.Sc ≤ L.sc.w'' D.R.n)) := by
  first | exact @GlobalTheory.EX.szRow_eta_le_w | exact GlobalTheory.EX.szRow_eta_le_w | (intros; apply GlobalTheory.EX.szRow_eta_le_w <;> assumption)
end _root_.GlobalTheory.T
