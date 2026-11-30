-- Prove2me | Theorems.hex_22.hex_6b.Thm_ThreeSumApsp_isPowPolylog_const
-- name    : ThreeSumApsp.isPowPolylog_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:10:30.868899+00:00
-- url     : https://prove2.me/theorems/226b2daf-8d35-4682-b292-1385cc92d3e0
-- title:
--   Three Sum Apsp: is Pow Polylog const
-- statement:
--   A constant is `Õ(1)`.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Util/Asymptotics/PowPolylog.lean#L188-L189
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Util/Asymptotics/PowPolylog.lean#L188-L189

import Definitions.hex_e2.hex_bb.Def_Submission_PaperStatements
import Definitions.hex_a3.hex_5f.Def_Submission_ThreeSumApsp_Util_Asymptotics_Dominated
import Definitions.hex_d6.hex_e7.Def_Submission_ThreeSumApsp_Util_Asymptotics_Powers
import Definitions.hex_1b.hex_76.Def_Submission_ThreeSumApsp_Util_Log
import Definitions.hex_72.hex_8b.Def_Submission_ThreeSumApsp_Util_Asymptotics_PowPolylog
set_option autoImplicit false
section
open Filter Asymptotics
open ThreeSumApsp
variable {f g : ℕ → ℝ} {a b : ℝ}

theorem ThreeSumApsp.isPowPolylog_const (c : ℝ) : IsPowPolylog (fun _ => c) 0 := by sorry
