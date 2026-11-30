-- Prove2me | solution 1 for ThreeSumApsp.isBigOPow_natCast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:05:11.899242+00:00
-- url     : https://prove2.me/submissions/8acd2e4e-1881-486e-a594-d891744ff92f

import Definitions.hex_e2.hex_bb.Def_Submission_PaperStatements
import Definitions.hex_a3.hex_5f.Def_Submission_ThreeSumApsp_Util_Asymptotics_Dominated
import Definitions.hex_d6.hex_e7.Def_Submission_ThreeSumApsp_Util_Asymptotics_Powers
import Definitions.hex_1b.hex_76.Def_Submission_ThreeSumApsp_Util_Log
import Definitions.hex_72.hex_8b.Def_Submission_ThreeSumApsp_Util_Asymptotics_PowPolylog
import Theorems.hex_94.hex_33.Thm_ThreeSumApsp_isBigOPow_rpow

set_option autoImplicit false
section
open Filter Asymptotics
open ThreeSumApsp
variable {f g : ℕ → ℝ} {a b : ℝ}
namespace ThreeSumApsp
theorem _root_.solution : IsBigOPow (fun n : ℕ => (n : ℝ)) 1 := by
  simpa only [Real.rpow_one] using isBigOPow_rpow 1
end ThreeSumApsp
