-- Prove2me | Theorems.hex_41.hex_98.Thm_ThreeSum_LightZetaStages_program_procs
-- name    : ThreeSum.LightZetaStages.program_procs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:49:29.99631+00:00
-- url     : https://prove2.me/theorems/41980cad-2e5d-4d1e-8eb4-c8957fdc7e2a
-- title:
--   Light Zeta Stages: program procs
-- statement:
--   The Light Zeta Stages construction uses the program procs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightZetaStages.lean#L178-L179
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightZetaStages.lean#L178-L179

import Definitions.hex_6c.hex_34.Def_Submission_ThreeSum_LightZetaPass
import Definitions.hex_59.hex_82.Def_Submission_ThreeSum_LightDownsetSize
import Definitions.hex_5f.hex_c1.Def_Submission_ThreeSum_SubsetStages
import Definitions.hex_fa.hex_65.Def_Submission_ThreeSum_LightZetaStages
import Theorems.hex_5d.hex_8b.Thm_ThreeSum_LightDownsetSize_program_procs
import Theorems.hex_ce.hex_6c.Thm_ThreeSum_LightSubsetSetup_program_procs
import Theorems.hex_6c.hex_ca.Thm_ThreeSum_LightZetaCell_program_procs
import Theorems.hex_20.hex_73.Thm_ThreeSum_LightZetaPass_program_procs

set_option autoImplicit false
open ThreeSum ThreeSum.LightZetaStages
open Light ThreeSum.SubsetAddress ThreeSum.SubsetStages ThreeSum.LightZetaCell
open ThreeSum.LightPascal ThreeSum.LightSubsetAddress
variable {lim : Limits} {P : Program}

theorem ThreeSum.LightZetaStages.program_procs : LightSubsetSetup.Procs program 6 7 8 9 10 11 12 := by sorry
