-- Prove2me | solution 1 for O3.stage9Execution_succ_current
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:58:06.763302+00:00
-- url     : https://prove2.me/submissions/b5a69fab-ee1d-4448-903c-1211699f8d78

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_0e.hex_94.Def_O3_Stage9Telescoping
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Theorems.hex_e1.hex_dc.Thm_O3_ogmgState_succ_current

set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution {d : ℕ} (n : ℕ)
    (oracle : PairOracle d) (M : ℝ) (U : Vec d) (i : ℕ) :
    (ogmgState (stage9ExecutionConfig n oracle M U) (i + 1)).current =
      ogmgV (stage9ExecutionConfig n oracle M U) i +
        (((stage9Theta n i - 1) * (2 * stage9Theta n (i + 1) - 1)) /
          (stage9Theta n i * (2 * stage9Theta n i - 1))) •
            (ogmgV (stage9ExecutionConfig n oracle M U) i -
              (ogmgState (stage9ExecutionConfig n oracle M U) i).previousV) +
        ((2 * stage9Theta n (i + 1) - 1) /
          (2 * stage9Theta n i - 1)) •
            (ogmgV (stage9ExecutionConfig n oracle M U) i -
              (ogmgState (stage9ExecutionConfig n oracle M U) i).current) := by
  exact ogmgState_succ_current (stage9ExecutionConfig n oracle M U) i
end O3
