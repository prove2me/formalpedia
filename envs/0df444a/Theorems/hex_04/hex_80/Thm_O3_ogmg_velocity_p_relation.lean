-- Prove2me | Theorems.hex_04.hex_80.Thm_O3_ogmg_velocity_p_relation
-- name    : O3.ogmg_velocity_p_relation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:28:55.462907+00:00
-- url     : https://prove2.me/theorems/0480678f-fabe-43d3-82e6-730ed9da5747
-- title:
--   O3: ogmg velocity p relation
-- statement:
--   The actual iterate recursion produces the precise velocity identity used
--   by the frozen quadratic telescoping proof.  This is proved for every natural
--   index, hence in particular at the terminal endpoint `i=n`; no extrapolated
--   iterate hypothesis is introduced.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L149-L212
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Execution.lean#L149-L212

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
set_option autoImplicit true
open scoped BigOperators
open O3

theorem O3.ogmg_velocity_p_relation (cfg : OGMGExecutionConfig d)
    (hM : cfg.M ≠ 0)
    (hθ : ∀ i, cfg.theta i ≠ 0)
    (hden : ∀ i, 2 * cfg.theta i - 1 ≠ 0) :
    ∀ i,
      cfg.M • (ogmgV cfg i - (ogmgState cfg i).previousV) =
        (-cfg.theta i) •
          (stage9P cfg.theta (ogmgGradient cfg) i +
            stage9P cfg.theta (ogmgGradient cfg) (i + 1)) := by sorry
