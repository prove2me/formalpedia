-- Prove2me | Theorems.hex_1b.hex_73.Thm_GroundTheory_Global_re_eq_zero_of_norm_exp_one_cpow
-- name    : GroundTheory.Global.re_eq_zero_of_norm_exp_one_cpow
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T05:23:48.175798+00:00
-- url     : https://prove2.me/theorems/1b73b311-2095-4e92-ad09-73b47584c3e5
-- title:
--   Global: re eq zero of norm exp one cpow
-- statement:
--   The Global construction uses the re eq zero of norm exp one cpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ArchCharsUnitary.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ArchCharsUnitary.lean#L9-L12

import Mathlib
import Definitions.hex_6a.hex_3c.Def_GroundTheory_GlobalFields_TateThesis_ArchChars
import Definitions.hex_d1.hex_5a.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnits
import Definitions.hex_6d.hex_3f.Def_GroundTheory_GlobalFields_TateThesis_ArchCharsUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Complex

theorem GroundTheory.Global.re_eq_zero_of_norm_exp_one_cpow {s : ℂ}
    (h : ‖((Real.exp 1 : ℝ) : ℂ) ^ s‖ = 1) : s.re = 0 := by sorry
