-- Prove2me | Theorems.hex_06.hex_c6.Thm_O3_ogmgObservation_value
-- name    : O3.ogmgObservation_value
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:13:55.483889+00:00
-- url     : https://prove2.me/theorems/06c68a18-6a33-48fe-b439-ad0b7b2160b4
-- title:
--   O3: ogmg Observation value
-- statement:
--   The O3 construction uses the ogmg Observation value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L96-L97
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L96-L97

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.ogmgObservation_value (cfg : OGMGExecutionConfig d) (i : ℕ) :
    (ogmgObservation cfg i).value = cfg.oracle.value (ogmgState cfg i).current := by sorry

attribute [defeq] O3.ogmgObservation_value
