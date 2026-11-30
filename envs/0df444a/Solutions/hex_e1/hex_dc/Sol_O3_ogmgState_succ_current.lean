-- Prove2me | solution 1 for O3.ogmgState_succ_current
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:06.824697+00:00
-- url     : https://prove2.me/submissions/dea4e807-079d-43ab-8671-ee2f811a3f76

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution

set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution (cfg : OGMGExecutionConfig d) (i : ℕ) :
    (ogmgState cfg (i + 1)).current =
      ogmgV cfg i +
        (((cfg.theta i - 1) * (2 * cfg.theta (i + 1) - 1)) /
          (cfg.theta i * (2 * cfg.theta i - 1))) •
            (ogmgV cfg i - (ogmgState cfg i).previousV) +
        ((2 * cfg.theta (i + 1) - 1) / (2 * cfg.theta i - 1)) •
          (ogmgV cfg i - (ogmgState cfg i).current) := by
  rfl
end O3
